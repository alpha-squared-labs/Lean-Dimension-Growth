/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveHomWeights
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightConstantFrobenius
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-! Normalize the Frobenius weights at all coefficient embeddings by the
geometrically constant representation attached to a rational closed point. -/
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


private theorem matrixPower_radius {L : Type*} [Field L] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) L) (e : L →+* ℂ) {R : ℝ}
    (h : ∀ z, (A.charpoly.map e).IsRoot z → ‖z‖ = R) (a : ℕ) (ha : 0 < a)
    (z : ℂ) (hz : ((A^a).charpoly.map e).IsRoot z) : ‖z‖ = R^a := by
  rw [← Matrix.charpoly_map,← RingHom.mapMatrix_apply,map_pow,← Matrix.mem_spectrum_iff_isRoot_charpoly,
    spectrum.map_pow_of_pos _ ha] at hz
  obtain ⟨v,hv,rfl⟩ := hz
  rw [norm_pow,h v]
  rwa [← Matrix.charpoly_map,← Matrix.mem_spectrum_iff_isRoot_charpoly]

include agree in
/-- For a pure coefficient system whose weight can vary with the embedding,
a rational stalk yields an actual continuous geometrically constant system.
Its Hom into the original system has the strict compact H¹ bound. -/
theorem coefficientCompact_rationalStalkTwist (s : closedPoints U.obj) (one : residueDegree f s.val = 1)
    (pure : ∀ e : E →+* ℂ, (∀ c, e (algebraMap ℚ_[2] E c) = ι c) →
      ∃ R : ℝ, 0 < R ∧ ∀ y z, ((σ (Fr y)).val.charpoly.map e).IsRoot z → ‖z‖ = R ^ residueDegree f y.val) :
    ∃ (τ : EtaleFundamentalGroup U.obj x →* GL (Fin r) E) (hc : Continuous (restrictScalarsRep b τ)),
      (∀ g ∈ (etaleFundamentalGroupMap f x).toMonoidHom.ker, τ g = 1) ∧
      (∀ y : closedPoints U.obj, τ (Fr y) = (σ (Fr s)) ^ residueDegree f y.val) ∧
      ∀ z : ℂ, (coefficientCompactPolynomial B U f j p n hcard hp x E b
        (kroneckerRepresentation (contragredient τ) σ)
        (continuous_restrictScalarsRep_kroneckerRepresentation b (continuous_restrictScalarsRep_contragredient b hc) ct)
        θ 1).IsRoot z → ‖z‖ ≤ Real.sqrt (Fintype.card k) ∧ ‖z‖ < Fintype.card k := by
  have := compactSpace_etaleFundamentalGroup U.obj x
  have := t2Space_etaleFundamentalGroup U.obj x
  obtain ⟨c,hc,trivial,atFrob⟩ := constantFrobenius_hom f x p n hcard (Fr s)
  let τ := σ.comp c
  have cont : Continuous (restrictScalarsRep b τ) := ct.comp hc
  have stalk (y : closedPoints U.obj) : τ (Fr y) = (σ (Fr s)) ^ residueDegree f y.val := by
    simp only [τ,MonoidHom.comp_apply,atFrob,map_pow]
  refine ⟨τ,cont,fun g hg ↦ by simp only [τ,MonoidHom.comp_apply,trivial g hg,map_one],stalk,?_⟩
  apply coefficientHom_degreeOne_strict B U f j p n hcard hp x E b τ cont ι θ agree σ ct
  intro e he y
  obtain ⟨R,pos,abs⟩ := pure e he
  refine ⟨R^residueDegree f y.val,pow_pos pos _,?_,abs y⟩
  intro v hv
  rw [stalk,Units.val_pow_eq_pow_val] at hv
  exact matrixPower_radius _ e (fun a ha ↦ by simpa only [one,pow_one] using abs s a ha)
    _ (residueDegree_pos f y.val y.property) v hv

end DimensionGrowth
