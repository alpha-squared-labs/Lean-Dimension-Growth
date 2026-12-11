/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonPerfectTower
import StacksFrontier.Homology.DerivedCategory.InverseSystem.PerfectTowerReduction
import Mathlib.RingTheory.Localization.BaseChange

/-! The rational rank of a perfect binary tower with one free cyclic
cohomology group at every precision. -/

@[expose] public noncomputable section
open CategoryTheory Module Stacks.InverseSystem
open scoped TensorProduct
namespace DimensionGrowth.Marmon
universe v

/-- If the group in a fixed degree is cyclic of full order at every
precision, the rational cohomology in that degree has dimension one.
The same power of two takes every finite level into the image of the
integral limit. This forces a nontorsion class in that limit. -/
theorem perfectTower_rationalRank_of_cyclicLevels (T : PerfectTower.{v} 2) (i : ℤ)
    (cyclic : ∀ n, Nonempty (levelCohomology T i n ≃+ ZMod (2^(n+1)))) :
    finrank ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] limitCohomology T i) = 1 := by
  have := finite_limitCohomology T i
  let binary := (cyclic 0).some
  let e₀ := LinearEquiv.ofBijective (binary.toAddMonoidHom.toZModLinearMap 2) binary.bijective
  have one : finrank (ZMod 2) (levelCohomology T i 0) = 1 :=
    e₀.finrank_eq.trans (Module.finrank_self _)
  apply Nat.le_antisymm ((perfectTower_rationalRank_le_binary T i).trans_eq one)
  by_contra! small
  have : Subsingleton (ℚ_[2] ⊗[ℤ_[2]] limitCohomology T i) :=
    (Module.finrank_zero_iff (R := ℚ_[2])).mp (by omega)
  obtain ⟨k, annihilates⟩ := Stacks.EtaleCohomology.LAdicPairing.exists_pow_smul_eq_zero_of_mem_torsion
    (p := 2) (M := limitCohomology T i)
  obtain ⟨c, projects⟩ := exists_eq_pow_smul_of_limitCohomologyProjection_eq_zero_and_pow_smul_mem_range T i
  let n := k+c
  let e := (cyclic n).some
  obtain ⟨x, hx⟩ := (projects n).2 (e.symm 1)
  have torsion : x ∈ Submodule.torsion ℤ_[2] (limitCohomology T i) :=
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ_[2])
      (TensorProduct.mk ℤ_[2] ℚ_[2] (limitCohomology T i) 1)).mp (Subsingleton.elim _ _)
  have killed := annihilates x torsion
  change ((2 : ℕ) : ℤ_[2]) ^ k • x = 0 at killed
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at killed
  have van : (2^n : ℕ) • (1 : ZMod (2^(n+1))) = 0 := by
    calc
      _ = e ((2^k : ℕ) • ((2^c : ℕ) • e.symm 1)) := by
        rw [map_nsmul, map_nsmul, e.apply_symm_apply, smul_smul, ← pow_add]
      _ = 0 := by rw [← hx, ← map_nsmul, killed, map_zero, map_zero]
  have divides : 2^(n+1) ∣ 2^n := (ZMod.natCast_eq_zero_iff ..).mp
    (by simpa only [nsmul_eq_mul, mul_one] using van)
  exact (Nat.not_dvd_of_pos_of_lt (by positivity)
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n))) divides

end DimensionGrowth.Marmon
