/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProjectiveLineBinaryComparison
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineEndpointFibres

/-! Vanishing of the original compact image on the full unit-pivot chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections ArtinSchreierTwist EtaleBaseChange
attribute [local instance] geometricGerm_henselian
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (K : Type) [Field K] {Λ : Type} [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ
local notation "T" => standardLineProjectiveCompactification K
local notation "secs" Y:arg => (sheafSections (Scheme.smallEtaleTopology Y) M).obj (op (baseObject Y))
variable {V S : Scheme.{0}} {g : S ⟶ Spec (.of K)} {a : V ⟶ (standardLineProjectiveCompactification K).Xbar} {p : V ⟶ S}

/-- Fibrewise vanishing implies relative vanishing for a sheaf of finite
exponent on any base change of the projective parameter line. -/
theorem projectiveParameter_higher_zero_of_fibres (sq : IsPullback a p (T).p g)
    (F : Sheaf V.smallEtaleTopology M) (m : ℕ) [NeZero m] (ann : m • 𝟙 F = 0) (d : ℕ)
    (fibres : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S),
      IsZero (((secs (pullback p s)).rightDerived d).obj
        ((arithmeticPullback (pullback.fst p s) M).obj F))) :
    IsZero (((EtaleBaseChange.push p Λ).rightDerived d).obj F) := by
  have : IsProper p := MorphismProperty.of_isPullback sq (inferInstanceAs (IsProper (T).p))
  obtain ⟨U,V',_,_,cover⟩ := projectiveLine_relativeCharts K g sq
  have pts := Scheme.isConservative_pointSmallEtale (fun x : S ↦ geometricPoint x) (by
    ext y
    simp only [Set.mem_iUnion,Set.mem_range,iff_true,Set.mem_univ]
    exact ⟨y,default,geometricPoint_image y⟩)
  apply ((pts.jointlyReflectIsomorphisms M).isZero_iff).mpr
  rintro ⟨_,⟨x⟩⟩
  let s := geometricPoint x
  let Ω := AlgebraicClosure (IsLocalRing.ResidueField (etaleCartierRingGerm s))
  let t := fourierGermAlgebraicPoint s
  let cmp := fourierTwoRelativeAffineGeometricStalk s p U V' cover m F ann d
  let G := (arithmeticPullback (pullback.fst p t) M).obj F
  have van := fibres Ω t
  have := ModuleCat.isZero_iff_subsingleton.mp van
  have : Subsingleton (Sheaf.H.{0} (underlyingAbelian G) d) :=
    (geometricModuleDerivedSections G d).addCommGroupIsoToAddEquiv.symm.injective.subsingleton
  exact ModuleCat.isZero_iff_subsingleton.mpr cmp.injective.subsingleton

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality ArtinSchreierTwist EtaleCompactSections
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
  (h l : Vec k n) (D : Chart (Alg k) (t+2)) {Λ : Type} [Field Λ] [Finite Λ] [CharP Λ 2]
  (ψ : AddChar k Λ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (i : Fin f)
local notation "U" => unitChart D (E.freeCoefficientPolynomial h l) i
local notation "R" => chartRing (U)
local notation "S" => MvPolynomial {j : Fin f // j≠i} (R)
local notation "π" => standardCompactLineProjection (S)
local notation "piv" => freePivotProjection (R) i
local notation "F" => E.freeChartCharacter h l (U) Λ ψ
local notation "T" => standardLineProjectiveCompactification k
local notation "M" => ModuleCat.{0} Λ
local notation "L" A:arg => characterSheaf Polynomial.X (finiteEtale_fibre k (Polynomial A) Polynomial.X).1 ψ
include odd nt

/-- On every nonempty unit-pivot chart the actual endpoint character has zero
derived compact image along the pivot, with all remaining variables in the base. -/
theorem unitChart_compactPivot_isZero [Nontrivial (R)] :
    ∃ C : TauCeti.Compactification (piv), IsZero ((chartCompactImage C Λ).obj (F)) := by
  obtain ⟨e,coeff,_,⟨sheafIso⟩⟩ := E.unitChart_characterPullback h l D ψ i
  let W := standardLineBaseCompactification k (S) (T)
  let a : CommRingCat.of (Polynomial (S)) ⟶ CommRingCat.of (Poly (R) f) := CommRingCat.ofHom e.toRingHom
  let u := Spec.map a
  have : IsIso a := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have : IsIso u := inferInstanceAs (IsIso (Spec.map a))
  have w : u ≫ (π) = (piv) := by
    dsimp only [u, standardCompactLineProjection, freePivotProjection]
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext coeff))
  let C := W.precomp u w
  let c := standardLineCompactPullback k (S) (T) ψ ≪≫ compactInteriorIso W u w Λ (L S) ≪≫
    (extensionByZero C.j Λ).mapIso sheafIso
  refine ⟨C,compactBoundedImage_isZero _ _ fun d ↦ ?_⟩
  let g := Spec.map (CommRingCat.ofHom (algebraMap k (S)))
  let sq := IsPullback.of_hasPullback (T).p g
  let A := (arithmeticPullback (pullback.fst (T).p g) M).obj ((extensionByZero (T).j Λ).obj (L k))
  have zero := projectiveParameter_higher_zero_of_fibres k sq A 2
    (coefficientAnnihilator_of_ring A (CharP.cast_eq_zero Λ 2)) d
    (fun Ω _ _ s ↦ standardLineParameter_geometricFibre_isZero k ψ odd nt sq Ω s d)
  exact zero.of_iso (((EtaleBaseChange.push C.p Λ).rightDerived d).mapIso c).symm

end DimensionGrowth.Endpoint
