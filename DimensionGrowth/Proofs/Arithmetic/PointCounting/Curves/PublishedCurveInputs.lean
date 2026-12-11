/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.UniformAffineCurveCount
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Hypersurface bounds for `Claim.publishedCounting`, including the plane case, and their
combination with the curve bounds. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

def BCKHypersurfaceBounds (K : Type) [Field K] [NumberField K] (N : ℕ) (C : ℝ) (κ : ℕ) : Prop :=
  ∀ (F : Poly K (N+1)) (δ : ℕ) (B : ℝ), F.IsHomogeneous δ → Irreducible F → 2≤B →
    (4≤δ → CardBound (atHeight (hypersurface F) B) (C*δ^2*B^(N-1)*(Real.log (3*B))^κ)) ∧
    (δ=3 → CardBound (atHeight (hypersurface F) B)
      (C*B^((N:ℝ)-2+2/Real.sqrt 3)*(Real.log (3*B))^κ))

private theorem BCKHypersurfaceBounds.weaken {K : Type} [Field K] [NumberField K] {N u v : ℕ} {C D : ℝ}
    (h : BCKHypersurfaceBounds K N C u) (cd : C≤D) (dp : 0≤D) (uv : u≤v) : BCKHypersurfaceBounds K N D v := by
  intro F δ B hom irr big
  have bo : 1≤B := by linarith
  have lo : 1≤Real.log (3*B) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (le_mul_of_one_le_right (by norm_num) bo))
  have nonneg := zero_le_one.trans bo
  have logs := pow_le_pow_right₀ lo uv
  obtain ⟨large,cubic⟩ := h F δ B hom irr big
  constructor
  · intro hd
    apply (large hd).weaken
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cd (sq_nonneg _)) (pow_nonneg nonneg _))
      logs (pow_nonneg (zero_le_one.trans lo) _) (by positivity)
  · intro hd
    apply (cubic hd).weaken
    exact mul_le_mul (mul_le_mul_of_nonneg_right cd (Real.rpow_nonneg nonneg _))
      logs (pow_nonneg (zero_le_one.trans lo) _) (by positivity)

/-- The projective plane case of Theorem 4 follows from the
degree-uniform projective curve bound over the original number field. -/
theorem bck_planeHypersurfaces (K : Type) [Field K] [NumberField K] :
    ∃ C≥(1:ℝ), BCKHypersurfaceBounds K 2 C 12 := by
  obtain ⟨C,cOne,curves⟩ := uniformProjectiveCurve_count K 2
  refine ⟨9*C,by linarith,?_⟩
  intro F δ B hom irr bTwo
  have bo : 1≤B := by linarith
  have bp := zero_le_one.trans bo
  have lo : 0≤Real.log (3*B) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num) bo)
  have cp := zero_le_one.trans cOne
  let I := Ideal.span {F}
  have eq : idealPoints I=hypersurface F := by
    ext p
    change p.rep∈zeroLocus K (Ideal.span {F}) ↔ eval p.rep F=0
    simp only [zeroLocus_span,Set.mem_ofPred_eq,Set.mem_singleton_iff,forall_eq,aeval_eq_eval]
  have count (hd : 2≤δ) := curves I B (projectiveIdeal_of_irreducibleForm hom irr hd)
    (hypersurface_dimDegree (d:=1) hom irr.ne_zero (by omega)) (by omega) bTwo
  rw [eq] at count
  constructor
  · intro hd
    apply (count (by omega)).weaken
    have δpos : 0<(δ:ℝ) := by exact_mod_cast (show 0<δ by omega)
    have pow := Real.rpow_le_rpow_of_exponent_le bo (show 2/(δ:ℝ)≤1 by
      rw [div_le_iff₀ δpos,one_mul]; exact_mod_cast (show 2≤δ by omega))
    rw [Real.rpow_one] at pow
    simpa only [Nat.reduceSub,pow_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [cp] : C≤9*C) (sq_nonneg _)) pow
        (Real.rpow_nonneg bp _) (by positivity)) (pow_nonneg lo 12)
  · rintro rfl
    apply (count (by decide)).weaken
    have sqrtpos := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)
    have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    have ex : (2:ℝ)/3≤2/Real.sqrt 3 := (div_le_div_iff₀ (by norm_num) sqrtpos).mpr (by nlinarith)
    have pow := Real.rpow_le_rpow_of_exponent_le bo ex
    norm_num only [Nat.cast_ofNat,sub_self,zero_add] at *
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg lo 12)
    calc
      C*9*B^((2:ℝ)/3) ≤ C*9*B^((2:ℝ)/Real.sqrt 3) :=
        mul_le_mul_of_nonneg_left pow (by positivity)
      _ = 9*C*B^((2:ℝ)/Real.sqrt 3) := by ring

/-- Theorem 4 of Binyamini, Cluckers and Kato supplies the hypersurface bounds in projective
ambient dimension at least three. The two curve bounds and the plane case combine with these
bounds to give `Claim.publishedCounting` with a common uniform constant. -/
theorem publishedCounting_of_higherHypersurfaces
    (higher : ∀ (K : Type) [Field K] [NumberField K] (N : ℕ), 3≤N →
      ∃ C κ, 0<C ∧ BCKHypersurfaceBounds K N C κ) : Claim.publishedCounting := by
  intro K _ _ N two
  obtain ⟨P,pOne,proj⟩ := uniformProjectiveCurve_count K N
  obtain ⟨A,aOne,aff⟩ := uniformAffineCurve_count K N
  obtain ⟨H,κ,hPos,hyp⟩ : ∃ H κ,0<H ∧ BCKHypersurfaceBounds K N H κ := by
    by_cases plane : N=2
    · subst N
      obtain ⟨H,one,h⟩ := bck_planeHypersurfaces K
      exact ⟨H,12,zero_lt_one.trans_le one,h⟩
    exact higher K N (by omega)
  let C := max H (max A P)
  have hc : H≤C := le_max_left ..
  have ac : A≤C := (le_max_left ..).trans (le_max_right ..)
  have pc : P≤C := (le_max_right ..).trans (le_max_right ..)
  have cp := hPos.trans_le hc
  refine ⟨C,max κ 12,cp,?_,hyp.weaken hc cp.le (le_max_left ..)⟩
  intro I δ B hi deg big
  have bo : 1≤B := by linarith
  have logOne : 1≤Real.log (3*B) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (le_mul_of_one_le_right (by norm_num) bo))
  have logpos := zero_le_one.trans logOne
  constructor
  · intro dOne
    apply (proj I B hi deg dOne big).weaken
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pc (sq_nonneg _))
      (Real.rpow_nonneg (zero_le_one.trans bo) _)) (pow_nonneg logpos _)
  · intro dTwo
    apply (aff I B hi deg dTwo big).weaken
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ac (sq_nonneg _))
      (Real.rpow_nonneg (zero_le_one.trans bo) _)) (pow_le_pow_right₀ logOne (le_max_right ..))
      (pow_nonneg logpos _) (by positivity [cp.le,zero_le_one.trans bo])

end DimensionGrowth
