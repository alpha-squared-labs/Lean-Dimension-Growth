/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.IntegralPlaneReduction
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibilityLifts
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes

/-! A nonzero maximal minor of a bounded integral frame preserves
the dimension needed for the saturated reduction of a rational plane. -/

public noncomputable section
open Matrix Module NumberField
namespace DimensionGrowth

theorem integralPlane_rankCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) :
    ∃ e ≥ (1:ℝ), ∀ B ≥ (2:ℝ), ∀ E : Submodule K (Vec K n), planeHeight E ≤ B^A →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ) ≤ B^e ∧
        ∀ (k : Type) [Field k] (φ : 𝓞 K →+* k), φ z≠0 → finrank K E ≤ finrank k (integralPlaneReduction E φ) := by
  obtain ⟨t,ht,basis⟩ := flagSmallPlaneBasis K n A
  let d := finrank ℚ K
  obtain ⟨e,he,cap⟩ := constant_times_power_bound ((n.factorial:ℝ)^d) (t*n)
  refine ⟨e,he,?_⟩
  intro B big E small
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  obtain ⟨b,box⟩ := basis B big E small
  let r := finrank K E
  let M : Matrix (Fin r) (Fin n) (𝓞 K) := Matrix.of fun i j ↦ ⟨(b i : Vec K n) j,(box i).1 j⟩
  let ι := algebraMap (𝓞 K) K
  have rank : (M.map ι).rank=r :=
    (show LinearIndependent K (M.map ι).row from b.linearIndependent.map' E.subtype E.ker_subtype).rank_matrix.trans
      (Fintype.card_fin _)
  obtain ⟨p,q,minor⟩ := (flagFrame_rank_iff_minor (M.map ι) r).mp rank.ge
  let Z := M.submatrix p q
  have nz : Z.det≠0 := fun eq ↦ minor ((ι.map_det Z).symm.trans ((congrArg ι eq).trans ι.map_zero))
  have gr : r ≤ n := (Submodule.finrank_le E).trans_eq (Module.finrank_fin_fun K)
  have size := integralDet_width (Z.map ι) (B^t) (Real.rpow_nonneg bp.le _)
    (fun i j ↦ ⟨(box (p i)).1 (q j),(box (p i)).2 (q j)⟩)
  rw [←show ι Z.det=(Z.map ι).det from ι.map_det Z,Fintype.card_fin] at size
  have scale := Real.one_le_rpow bo (zero_le_one.trans ht)
  have detNorm := norm_le_relativeWidth (by positivity) Z.det size
  refine ⟨Z.det,nz,detNorm.trans (le_trans ?_ (cap B big)),?_⟩
  · rw [Real.rpow_mul_natCast bp.le]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.factorial_le gr) _)
      (pow_le_pow_right₀ scale gr) (pow_nonneg (Real.rpow_nonneg bp.le _) _) (pow_nonneg (Nat.cast_nonneg _) _)
  · intro k _ φ unit
    have lower : r ≤ (M.map φ).rank := (flagFrame_rank_iff_minor _ _).mpr ⟨p,q,(φ.map_det Z).symm.trans_ne unit⟩
    have planes : Submodule.span k (Set.range (M.map φ).row) ≤ integralPlaneReduction E φ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨M i,(b i).property,rfl⟩
    have sz : finrank k (Submodule.span k (Set.range (M.map φ).row))=(M.map φ).rank :=
      Matrix.finrank_span_range_row _
    exact lower.trans (sz ▸ Submodule.finrank_mono planes)

end DimensionGrowth
