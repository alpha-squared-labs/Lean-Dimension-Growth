/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueArithmeticRanks
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneSignedUnitProjector
import all DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineSpaceComparison
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalRanks
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueFunctions

/-! Even when the unit is identically one, the original signed arithmetic
tower on its prescribed principal chart computes the common geometric rank. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open EtaleCompactSections EtaleLinearHom BettiPhaseGraph EllipticArtinSchreier FourierConstructibleCurve
open ArtinSchreierTwist.FiniteCoefficients KummerSign
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 700000

section Geometry
variable {k : Type} [Field k] [Fintype k] {n : ℕ} {S : Set (Vec (Alg k) n)} {v u : Vec (Alg k) n → Alg k}
    (M : ConstructiblePhaseModel (k := k) S v) (U : ConstructiblePhaseModel (k := k) S u)
local notation "Ω" => Alg k
local notation "Qgeo" => fourierComponentRing S
local notation "B" => U.unitChart
local notation "π" => Spec.algebraMap (Qgeo) (B)
local notation "h" => algebraMap (Qgeo) (B)
local notation "Λ" => Integral k
local notation "pb" => arithmeticPullback (π) (ModuleCat.{0} (Λ))

def geometricUnitSelectorRestriction {b : ℕ} (cx : complexity S b) :
    M.cut ⋙ (pb) ≅ (pb) ⋙ U.unitChartCut := by
  change M.phaseChartSelector (R := Λ) (𝟙 _) ⋙ _ ≅ _ ⋙ U.phaseChartSelector (R := Λ) (π)
  rw [M.phaseChartSelector_eq _ cx,U.phaseChartSelector_eq _ cx]
  unfold chartSelector
  have eq : (chartSupportCut S (𝟙 _)).pull (π) = chartSupportCut S (π) := by
    simp [chartSupportCut,OpenClosedCut.pull_comp,supportChartMap]
  exact (chartSupportCut S (𝟙 _)).selectorBaseChange (π) (Λ) ≪≫
    Functor.isoWhiskerLeft (pb) (eqToIso (congrArg (fun T ↦ T.selector (Λ)) eq))

/-- On the constant-unit branch the localization is an isomorphism on
the whole closure. This comparison includes the entire constructible cut. -/
@[no_expose] def trivialUnitCompactIso {b : ℕ} (cx : complexity S b) (odd : ringChar k ≠ 2)
    (nz : ∀ x ∈ S, u x ≠ 0) (one : ∀ x ∈ S, u x = 1)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    M.compactModule odd ι ψ i ≅ M.signCompactModule U nz odd ι ψ i := by
  letI := phaseCoordinateRing_nontrivial M
  letI := U.unitChart_nontrivial nz
  letI := geometricTwo_neZero odd
  letI := ((algebraMap Ω (Qgeo)).comp (algebraMap k Ω)).toAlgebra
  letI := ((algebraMap Ω (B)).comp (algebraMap k Ω)).toAlgebra
  letI := finiteTypeSpecNoetherian Ω (B)
  have hu := phase_eq_one_of_constant U one
  let e := IsLocalization.atUnit (Qgeo) (B) U.phase (hu ▸ isUnit_one)
  haveI : IsIso (π) := by
    let f := CommRingCat.ofHom (h)
    have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr e.bijective
    exact inferInstanceAs (IsIso (Spec.map f))
  have fac : (π) ≫ Spec.algebraMap Ω (Qgeo) = Spec.algebraMap Ω (B) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq Ω (Qgeo) (B)).symm)
  let C := (fourierAmbientCoverModel (k := k) (K := Ω) M.phase).base
  let D := fourierIntegralLevelDiagram (k := k) M.phase
  let D' := fourierIntegralLevelDiagram (k := k) ((h) M.phase)
  let T := signedTower (k := k) ((h) M.phase) ((h) U.phase) (U.unitChartEtale odd nz)
  have two : IsUnit (2 : Ω) := (NeZero.ne (2 : Ω)).isUnit
  let s := signOneDiagramIso two ((h) U.phase) (U.unitChartEtale odd nz)
    ((congrArg (h) hu).trans (map_one (h))) D'
  let a := EndpointOrthogonality.phaseCoordinatePullback (k := k) (h)
    (fun x ↦ IsScalarTower.algebraMap_apply Ω (Qgeo) (B) (algebraMap k Ω x) |>.symm) M.phase ((h) M.phase) rfl
  let coeff := cutCoefficientTowerIso (a ≪≫ s.symm) (geometricUnitSelectorRestriction M U cx)
  let H := fourierCompactModuleFunctor (C.precomp (π) fac).j (Λ) i
  let t := Functor.isoWhiskerLeft (D ⋙ M.cut) (Fourier.interiorCompact C (π) fac (Λ) i) ≪≫
    Functor.isoWhiskerRight coeff H
  exact M.compactModuleOnModel_of_curveBaseChange EndpointOrthogonality.properCurveBaseChange C odd ι ψ i ≪≫
    (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (HasLimit.isoOfNatIso t) ≪≫
    (ConstructiblePhaseModel.signCompactOnModel (U := U) (P := M) nz odd (C.precomp (π) fac) ι ψ i).symm

end Geometry

section Arithmetic
variable {k : Type} [Field k] [Fintype k] {m n : ℕ} (A : Phase k m n) (t : Vec (Alg k) m)
    (M : ConstructiblePhaseModel (k := k) (A.domain t) (A.value t))
    (U : ConstructiblePhaseModel (k := k) (A.domain t) (A.unit t))
local notation "F₀" => ↥(parameterResidueField t)
local notation "I₀" => residueClosureIdeal A t
local notation "π₀" => Ideal.Quotient.mk (I₀)
local notation "φ" => residueClosureRingMap A t
local notation "Λ" => Integral k
variable (P Q : Poly (parameterResidueField t) n)
local notation "q₀" => Ideal.Quotient.mk (I₀) Q
local notation "B₀" => Localization.Away (q₀)
local instance : Algebra (F₀) (B₀) := coordinateUnitAlgebra (I₀) Q
local notation "f₀" => Spec.algebraMap (F₀) (B₀)
local notation "up" => sheafCompose (Spec (.of (B₀))).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ))

/-- A single signed tower works on every constructible polynomial fibre,
including those with a trivial quadratic factor. -/
theorem originalSignedArithmeticRank (desc : A.definedOver) {b : ℕ} (cx : complexity (A.domain t) b)
    (eqP : (φ) ((π₀) P) = M.phase) (eqQ : (φ) ((π₀) Q) = U.phase)
    (odd : ringChar k ≠ 2) (nz : ∀ x ∈ A.domain t, A.unit t x ≠ 0)
    (J : CompactificationOf (Over.mk (f₀))) (seed : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    Module.finrank Coeff ((stacksCharacterLimit ι ψ).obj
      ((residueSignedDiagram A t U P Q eqQ odd nz ⋙ (up)) ⋙
        compactSupportSheafCohomology (Λ) (f₀) J (Alg k) (i : ℤ))) =
        (seed.withGeometricRanks ι).rank A ψ t i := by
  apply (residueSignedArithmeticRank A t M U P Q desc cx eqP eqQ odd nz J ι ψ i).trans
  by_cases one : ∀ x ∈ A.domain t, A.unit t x = 1
  · exact (trivialUnitCompactIso M U cx odd nz one ι ψ i).toLinearEquiv.finrank_eq.symm.trans
      (constructibleGeometricAdditiveRank A t seed ι ψ M ⟨b,cx⟩ odd one i).symm
  · exact (geometricRanks_kummer seed ι A ψ t i M U nz odd one).symm

end Arithmetic
end DimensionGrowth.Deligne
