/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitFreeSpaceRegularAction
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitFreeSpaceRegularAction
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseAxisCompact
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointTateParameter
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactModelTower

/-! Compactification of the original unit chart over the geometric field
which retains the trivial scalar action in every degree and precision. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleBaseChange ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
    (h l : Vec k n) (D : Chart (Alg k) (t+2)) (odd : ringChar k ≠ 2) (i : Fin f)
local notation "Ω" => Alg k
local notation "U" => unitChart D (E.freeCoefficientPolynomial h l) i
local notation "R" => chartRing (U)
local notation "I" => {j : Fin f // j≠i}
local notation "S" => MvPolynomial (I) (R)
local notation "u" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : (R) →+* (S)))
local notation "s" => Spec.map (CommRingCat.ofHom ((chartMap (U)).comp MvPolynomial.C))
local notation "v" => freeChartProjection (U) f
local notation "P" => MvPolynomial.map (chartMap (U)) (E.freeVariablePolynomial h l)
local notation "π" => standardCompactLineProjection (S)

include odd in
/-- All parameters, including the nonpivot free coordinates, are compactified
over the geometric field. The resulting absolute model works simultaneously
for all levels of the original unit phase. -/
theorem unitChart_absoluteTower_action [Nontrivial (R)] :
    ∃ V : TauCeti.Compactification ((v) ≫ (s)), CompactModelTower Ω V.p ∧ RegularPhaseFixed (k := k) (P) V := by
  let : Algebra Ω (R) := ((chartMap (U)).comp MvPolynomial.C).toAlgebra
  have lt := chartParameter_locallyOfFiniteType (U)
  have ft : ((chartMap (U)).comp MvPolynomial.C).FiniteType :=
    (HasRingHomProperty.Spec_iff («P» := @LocallyOfFiniteType)).mp lt
  have : Algebra.FiniteType Ω (R) := RingHom.finiteType_algebraMap.mp ft
  have : Algebra.FiniteType Ω (S) := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType Ω (R)) (inferInstance : Algebra.FiniteType (R) (S))
  have : LocallyOfFiniteType (Spec.algebraMap Ω (S)) :=
    (HasRingHomProperty.Spec_iff («P» := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType Ω (S)))
  obtain ⟨C,tower⟩ := affine_hasCompactModelTower (Spec.algebraMap Ω (S))
  let b := Spec.algebraMap k Ω
  have base : Spec.algebraMap Ω (S) ≫ b = Spec.algebraMap k (S) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
  have par : (u) ≫ (s) = Spec.algebraMap Ω (S) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq Ω (R) (S)).symm)
  obtain ⟨e,coeff,gen,_⟩ := E.unitChart_characterPullback h l D (1 : AddChar k (ZMod 2)) i
  let a : CommRingCat.of (Polynomial (S)) ⟶ CommRingCat.of (Poly (R) f) := CommRingCat.ofHom e.toRingHom
  let θ := Spec.map a
  have : IsIso a := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have : IsIso θ := inferInstanceAs (IsIso (Spec.map a))
  have wp : θ ≫ (π) ≫ (u) = (v) := by
    change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦
      (coeff (MvPolynomial.C x)).trans ((freePivotEquiv (A := (R)) i).symm.commutes x)))
  have w : θ ≫ (π) ≫ Spec.algebraMap Ω (S) = (v) ≫ (s) := by rw [← par, ← wp]; simp only [Category.assoc]
  let V := compactLineOverModel k (S) b C base
  obtain ⟨U₀,U₁,h₀,h₁,cov⟩ := projectiveLine_relativeCharts k (C.p ≫ b)
    (IsPullback.of_hasPullback (standardLineProjectiveCompactification k).p (C.p ≫ b))
  refine ⟨V.precomp θ w, CompactModelTower.step _ C.p U₀ U₁ cov tower, ?_⟩
  intro m d z
  let χ := universal k (ZMod (2^m))
  let α := E.unitCoordinateCharacter h l D i e coeff gen χ
  exact compactInterior_fixed V θ w d (χ z) α (regularUnitOverModel_scalar b C base odd m z d)

include odd in
/-- The tower supplies an absolute compactification simultaneously fixed in
all degrees and at every precision. -/
theorem unitChart_absoluteRegular_action [Nontrivial (R)] :
    ∃ V : TauCeti.Compactification ((v) ≫ (s)), RegularPhaseFixed (k := k) (P) V := by
  obtain ⟨V,_,hV⟩ := E.unitChart_absoluteTower_action h l D odd i
  exact ⟨V,hV⟩

end DimensionGrowth.Endpoint
