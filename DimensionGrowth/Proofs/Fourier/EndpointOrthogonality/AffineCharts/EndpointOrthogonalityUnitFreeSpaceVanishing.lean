/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactLineOverModel
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitChartParameterVanishing

/-! A unit coefficient kills the compact image on the original parameter
base, after integrating all free variables. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K A : Type) [Field K] [CommRing A] [Algebra K A] {B : Scheme.{0}}
    {u : Spec (.of A) ⟶ B} (s : B ⟶ Spec (.of K)) (C : TauCeti.Compactification u)
    (hbase : u ≫ s = Spec.algebraMap K A)
local notation "T" => standardLineProjectiveCompactification K
local notation "W" => standardLineBaseCompactification K A (T)
local notation "q" => pullback.snd (T).p (C.p ≫ s)
local notation "i" => compactLineParameterOpen K A s C hbase
variable {Λ : Type} [CommRing Λ] (F : Sheaf (Spec (.of (Polynomial A))).smallEtaleTopology (ModuleCat.{0} Λ))
    (m : ℕ) [NeZero m] (ann : (m : Λ) = 0)
local notation "E" v:arg => extensionByZero v Λ
include m ann in
/-- A coefficient with zero compact higher images along the final free
coordinate has zero compact image over the original base. -/
theorem compactLineOverModel_isZero
    (van : ∀ d, IsZero ((chartCompactHigherImage (W) Λ d).obj F)) :
    IsZero ((chartCompactImage (compactLineOverModel K A s C hbase) Λ).obj F) := by
  obtain ⟨O,D,_,_,cov⟩ := projectiveLine_relativeCharts K (C.p ≫ s) (IsPullback.of_hasPullback (T).p (C.p ≫ s))
  let S := (E (W).j).obj F
  have zero : IsZero ((relativeImage (q) Λ).obj ((E (i)).obj S)) := by
    apply compactBoundedImage_isZero
    intro d
    exact ((E C.j).map_isZero (van d)).of_iso
      (properTwoChartHigher_extension (compactLineParameterOpen_cartesian K A s C hbase) O D cov m ann S d)
  let e := (relativeImage ((q) ≫ C.p) Λ).mapIso ((compactOpenExtensionComp (W).j (i) Λ).symm.app F) ≪≫
    (compactParameterDerivedComp (q) C.p Λ).app _
  exact ((push C.p Λ).rightDerivedFunctorPlus.map_isZero zero).of_iso e

/-- Compactify any finite set of polynomial parameters by reindexing the
standard finite product of projective lines. -/
def polynomialIndexCompactification (R I : Type) [CommRing R] [Fintype I] :
    TauCeti.Compactification (Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial I R))) := by
  let e := MvPolynomial.renameEquiv R (Fintype.equivFin I).symm
  let a := CommRingCat.ofHom e.toRingHom
  have : IsIso a := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  refine (polynomialSpaceCompactification R (Fintype.card I)).precomp (Spec.map a) ?_
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e.commutes))

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EtaleCompactSections EndpointOrthogonality EtaleBaseChange ArtinSchreierTwist
attribute [local instance] HasDerivedCategory.standard chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
  (h l : Vec k n) (D : Chart (Alg k) (t+2)) {Λ : Type} [Field Λ] [Finite Λ] [CharP Λ 2]
  (ψ : AddChar k Λ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (i : Fin f)
local notation "U" => unitChart D (E.freeCoefficientPolynomial h l) i
local notation "R" => chartRing (U)
local notation "I" => {j : Fin f // j≠i}
local notation "S" => MvPolynomial (I) (R)
local notation "u" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : (R) →+* (S)))
local notation "s" => Spec.algebraMap k (R)
local notation "π" => standardCompactLineProjection (S)
local notation "v" => freeChartProjection (U) f
local notation "T" => standardLineProjectiveCompactification k
local notation "W" => standardLineBaseCompactification k (S) (T)
local notation "M" => ModuleCat.{0} Λ
local notation "L" A:arg => characterSheaf Polynomial.X (finiteEtale_fibre k (Polynomial A) Polynomial.X).1 ψ
include odd nt in
/-- For a nontrivial character in a finite binary coefficient field, on
the whole unit chart all free variables jointly have zero compact image. -/
theorem unitChart_freeSpaceCompact_isZero [Nontrivial (R)] :
    ∃ V : TauCeti.Compactification (v), IsZero ((chartCompactImage V Λ).obj (E.freeChartCharacter h l (U) Λ ψ)) := by
  obtain ⟨e,coeff,_,⟨sheafIso⟩⟩ := E.unitChart_characterPullback h l D ψ i
  let a : CommRingCat.of (Polynomial (S)) ⟶ CommRingCat.of (Poly (R) f) := CommRingCat.ofHom e.toRingHom
  let θ := Spec.map a
  have : IsIso a := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have : IsIso θ := inferInstanceAs (IsIso (Spec.map a))
  have w : θ ≫ (π) ≫ (u) = (v) := by
    change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦
      (coeff (MvPolynomial.C x)).trans ((freePivotEquiv (A := (R)) i).symm.commutes x)))
  let C := polynomialIndexCompactification (R) (I)
  have hbase : (u) ≫ (s) = Spec.algebraMap k (S) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k (R) (S)).symm)
  let V := compactLineOverModel k (S) (s) C hbase
  let V' := V.precomp θ w
  let e' := compactInteriorIso V θ w Λ (L (S)) ≪≫ (extensionByZero V'.j Λ).mapIso sheafIso
  refine ⟨V',IsZero.of_iso ?_ ((relativeImage V.p Λ).mapIso e').symm⟩
  apply compactLineOverModel_isZero k (S) (s) C hbase _ 2 (CharP.cast_eq_zero Λ 2)
  intro d
  let g := Spec.algebraMap k (S)
  let sq := IsPullback.of_hasPullback (T).p g
  let P := (arithmeticPullback (pullback.fst (T).p g) M).obj ((extensionByZero (T).j Λ).obj (L k))
  have z := projectiveParameter_higher_zero_of_fibres k sq P 2
    (coefficientAnnihilator_of_ring P (CharP.cast_eq_zero Λ 2)) d
    (fun Ω _ _ x ↦ standardLineParameter_geometricFibre_isZero k ψ odd nt sq Ω x d)
  exact z.of_iso (((push (W).p Λ).rightDerived d).mapIso (standardLineCompactPullback k (S) (T) ψ)).symm

end DimensionGrowth.Endpoint
