/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveSimpleInduction
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierInducedPermutationClass
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupPermutationRealization

/-! The induced units are known on the entire family of subgroup covers.
Only nonunit simple classes in odd cyclic groups remain to be tested. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Module TauCeti
open scoped WithZero MonoidAlgebra Classical
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
    (C : CommonConductorCover Q)
local notation "F₀" => RatFunc (Alg k)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "Γ" => Gal(C.N/(F₀))
local notation "res" => (AlgEquiv.restrictNormalHom (F := F₀) (K₁ := GenericPoint (Alg k)) C.N)

/-- The geometric computation kills the induced unit for every subgroup
of the common Galois quotient, including the wildly ramified covers. -/
theorem CommonConductorCover.eulerDefect_inducedUnit
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker)
    (odd : ringChar k ≠ 2) (H : Subgroup (Γ)) :
    C.eulerDefect D descends odd (indK0 (κ) H 1) = 0 := by
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨B⟩ := exists_subgroupPermutationCover D C descends H
  let A : FDRep (κ) (Γ) := FDRep.of (sheetPermutationAction (κ) (Γ) ((Γ) ⧸ H))
  have op : IsOpen ((res).ker : Set (GeometricGroup (Alg k))) :=
    (isOpen_discrete ({1} : Set (Γ))).preimage (InfiniteGalois.restrictNormalHom_continuous C.N.toIntermediateField)
  let L := quotientResidualSystem D.u (res) descends op A
  rw [inducedUnit_eq_functionPermutationClass]
  exact (C.eulerDefect_eq_zero_iff D descends odd A L).mpr (B.realizationEulerPoincare D C H L)

/-- On restriction of the tests to a subgroup, every one of its
transitive permutation classes already has zero induced Euler defect. -/
theorem CommonConductorCover.eulerDefect_inducedCosets
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker)
    (odd : ringChar k ≠ 2) {H J : Subgroup (Γ)} (inc : J ≤ H) :
    C.eulerDefect D descends odd (indK0 (κ) H (permK0 (κ) H (H ⧸ J.subgroupOf H))) = 0 := by
  rw [← indK0_one, indK0_indK0 (κ) J inc, resK0_one]
  exact C.eulerDefect_inducedUnit D descends odd J

/-- On one faithful quotient the original integral curve formula requires
only the nonunit simple classes induced from odd cyclic subgroups. -/
theorem DescendedCurveCohomology.curveFormula_of_nonunitCyclicTests
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker)
    (odd : ringChar k ≠ 2)
    (tests : ∀ H : Subgroup (Γ), IsCyclic H → ¬ 2 ∣ Nat.card H →
      ∀ A : FGModuleCat.{0} (MonoidAlgebra (κ) H), IsSimpleModule (MonoidAlgebra (κ) H) A →
        (ExactK0.of A : ExactK0 (finiteModulesExactStructure (MonoidAlgebra (κ) H))) ≠ 1 →
        C.eulerDefect D descends odd (indK0 (κ) H (ExactK0.of A)) = 0) : CurveFormula E T := by
  apply D.curveFormula_of_inducedSimpleModules C descends odd
  intro H cy hc A sA
  by_cases eq : (ExactK0.of A : ExactK0 (finiteModulesExactStructure (MonoidAlgebra (κ) H))) = 1
  · rw [eq]
    exact C.eulerDefect_inducedUnit D descends odd H
  · exact tests H cy hc A sA eq
end DimensionGrowth.Fourier
