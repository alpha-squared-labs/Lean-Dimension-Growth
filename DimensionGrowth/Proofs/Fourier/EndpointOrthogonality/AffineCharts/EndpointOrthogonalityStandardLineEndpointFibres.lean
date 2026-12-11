/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineStalkDetection
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactDerivedConcentration

/-! Along a unit pivot of the original endpoint phase every compact geometric
fibre is zero, including the bounded-below derived object. The compactification
and the character are taken before specialization of the remaining variables. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EndpointOrthogonality
attribute [local instance] HasDerivedCategory.standard

/-- Vanishing of all classical higher images of a coefficient sheaf gives
vanishing of its full bounded-below derived direct image. -/
theorem compactBoundedImage_isZero {X Y : Scheme.{0}} (p : X ⟶ Y) {Λ : Type} [CommRing Λ]
    (G : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ))
    (van : ∀ d, IsZero (((EtaleBaseChange.push p Λ).rightDerived d).obj G)) :
    IsZero ((relativeImage p Λ).obj G) :=
  ((DerivedCategory.Plus.singleFunctor _ (0 : ℤ)).map_isZero (van 0)).of_iso
    (boundedRightDerived_single (EtaleBaseChange.push p Λ) G 0 (Iso.refl _) (fun d _ ↦ van d))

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

set_option maxHeartbeats 800000 in
/-- On every unit chart, with all other free variables still in the base, the
actual compactified character of the endpoint has zero derived direct image
on each algebraically closed geometric fibre. -/
theorem unitChart_geometricPivotFibre [Nontrivial (R)] :
    ∃ C : TauCeti.Compactification (piv),
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of (S))),
        IsZero ((relativeImage (pullback.snd C.p s) Λ).obj
          ((arithmeticPullback (pullback.fst C.p s) M).obj ((extensionByZero C.j Λ).obj (F)))) := by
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
  refine ⟨C,?_⟩
  intro Ω _ _ s
  let g := Spec.map (CommRingCat.ofHom (algebraMap k (S)))
  let b := pullback.fst (T).p g
  let a' := pullback.fst C.p s
  let v := pullback.snd C.p s
  let A := (extensionByZero (T).j Λ).obj (L k)
  let G := (arithmeticPullback a' M).obj ((extensionByZero C.j Λ).obj (F))
  apply compactBoundedImage_isZero v G
  intro d
  have z := standardLineParameter_geometricFibre_isZero k ψ odd nt
    (IsPullback.of_hasPullback (T).p g) Ω s d
  let s₀ := Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)))
  have pz : IsZero (s₀.sheafFiber.obj (((EtaleBaseChange.push v Λ).rightDerived d).obj G)) :=
    ((z.of_iso (EtaleBaseChange.pointHigherPush v ((arithmeticPullback a' M).obj
      ((arithmeticPullback b M).obj A)) d)).of_iso
        (s₀.sheafFiber.mapIso (((EtaleBaseChange.push v Λ).rightDerived d).mapIso
          ((arithmeticPullback a' M).mapIso c))).symm)
  have pts := Scheme.isConservative_pointSmallEtale (fun _ : Unit ↦ 𝟙 (Spec (.of Ω))) (by ext; simp)
  apply ((pts.jointlyReflectIsomorphisms M).isZero_iff).mpr
  rintro ⟨_,⟨x⟩⟩
  exact pz

end DimensionGrowth.Endpoint
