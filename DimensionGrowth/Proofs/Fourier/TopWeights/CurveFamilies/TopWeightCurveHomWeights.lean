/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveCoefficientWeights
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightHomSpectrum

/-! The strict compact degree-one bound for a pair of pure blocks whose
weights coincide at each extension of the coefficient embedding. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (B : BigEtaleSite.{0}) (U : B.Scheme) [IsNoetherian U.obj] [ConnectedSpace U.obj]
  {k : Type} [Field k] [Fintype k] (f : U.obj ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (p n : ℕ) [Fact p.Prime] [CharP k p]
  (hcard : Fintype.card k = p^n) (hp : 2 ≠ p) (x : GeometricPoint U.obj)
  (E : Type) [Field E] [Algebra ℚ_[2] E] [FiniteDimensional ℚ_[2] E] {d : ℕ}
  (b : Module.Basis (Fin d) ℚ_[2] E) {r : ℕ}
  (σ : EtaleFundamentalGroup U.obj x →* GL (Fin r) E) (ct : Continuous (restrictScalarsRep b σ))
  (ι : ℚ_[2] →+* ℂ) (θ : E →+* ℂ) (agree : ∀ c, θ (algebraMap ℚ_[2] E c) = ι c)
local notation "Fr" y:arg => geometricFrobeniusFamily f x y
local notation "Cσ" τ:arg c:arg => restrictScalarsRepCoefficientSheaf B U x b τ c


local notation "Homρ" t:arg => kroneckerRepresentation (contragredient σ) t
local notation "homCont" h:arg => continuous_restrictScalarsRep_kroneckerRepresentation b (continuous_restrictScalarsRep_contragredient b ct) h

include agree in
/-- On a pair of pure blocks the common stalk radius may depend on the point
and on the coefficient embedding. Then the genuine compact degree-one roots
have norm at most the square root of the cardinality of the base field. -/
theorem coefficientHom_degreeOne_strict {s : ℕ} (τ : EtaleFundamentalGroup U.obj x →* GL (Fin s) E)
    (cτ : Continuous (restrictScalarsRep b τ))
    (equalRadii : ∀ θ' : E →+* ℂ, (∀ c, θ' (algebraMap ℚ_[2] E c) = ι c) →
      ∀ y, ∃ R : ℝ, 0 < R ∧
        (∀ z, ((σ (Fr y)).val.charpoly.map θ').IsRoot z → ‖z‖ = R) ∧
        (∀ z, ((τ (Fr y)).val.charpoly.map θ').IsRoot z → ‖z‖ = R))
    (z : ℂ) (root : (coefficientCompactPolynomial B U f j p n hcard hp x E b
      (Homρ τ) (homCont cτ) θ 1).IsRoot z) :
    ‖z‖ ≤ Real.sqrt (Fintype.card k) ∧ ‖z‖ < Fintype.card k := by
  have units (e : E →+* ℂ) (he : ∀ c, e (algebraMap ℚ_[2] E c) = ι c)
      (y : closedPoints U.obj) (v : ℂ) (hv : (((Homρ τ) (Fr y)).val.charpoly.map e).IsRoot v) :
      ‖v‖ = 1 := by
    obtain ⟨R,pos,hσ,hτ⟩ := equalRadii e he y
    simpa only [div_self pos.ne'] using matrixHom_root_norm e σ τ (Fr y) pos pos hσ hτ hv
  obtain ⟨u,hu,eq⟩ := coefficientCompact_rootWeight_of_unitSpectrum B U f j p n hcard hp x E b
    (Homρ τ) (homCont cτ) ι θ agree units 1 z root
  have q : (1 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.one_lt_card (α := k)
  have le : (u : ℝ) ≤ 1 := by exact_mod_cast hu
  rw [eq,Real.sqrt_eq_rpow]
  exact ⟨Real.rpow_le_rpow_of_exponent_le q.le (by linarith),
    Real.rpow_lt_self_of_one_lt q (by linarith)⟩

include agree in
/-- End of a single block satisfies the strict bound even when the block's
own weight changes with the coefficient embedding. -/
theorem coefficientPureEnd_degreeOne_strict
    (pure : ∀ θ' : E →+* ℂ, (∀ c, θ' (algebraMap ℚ_[2] E c) = ι c) →
      ∀ y, ∃ R : ℝ, 0 < R ∧ ∀ z, ((σ (Fr y)).val.charpoly.map θ').IsRoot z → ‖z‖ = R)
    (z : ℂ) (root : (coefficientCompactPolynomial B U f j p n hcard hp x E b
      (Homρ σ) (homCont ct) θ 1).IsRoot z) :
    ‖z‖ ≤ Real.sqrt (Fintype.card k) ∧ ‖z‖ < Fintype.card k := by
  apply coefficientHom_degreeOne_strict B U f j p n hcard hp x E b σ ct ι θ agree σ ct _ z root
  intro e he y
  obtain ⟨R,h,norm⟩ := pure e he y
  exact ⟨R,h,norm,norm⟩

end DimensionGrowth
