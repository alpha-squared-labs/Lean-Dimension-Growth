/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarGlobalDifference
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarBoxWeight

/-! Control of the diagonal from the same off-diagonal correlations. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem absorb_firstMoment {x W a b : ℝ} (wp : 0<W) (ap : 0≤a)
    (bound : x^2 ≤ a*W^2+b*W*x) : x ≤ max 1 (a+b)*W := by
  rcases le_or_gt x W with small | big
  · exact small.trans (le_mul_of_one_le_left wp.le (le_max_left ..))
  · have linear : a*W^2 ≤ a*W*x := by
      rw [pow_two,←mul_assoc]
      exact mul_le_mul_of_nonneg_left big.le (mul_nonneg ap wp.le)
    have q := bound.trans (add_le_add linear le_rfl)
    have cap : x ≤ (a+b)*W := le_of_mul_le_mul_right (by
      simpa only [pow_two,add_mul] using q) (wp.trans big)
    exact cap.trans (mul_le_mul_of_nonneg_right (le_max_right ..) wp.le)

/-- A uniform bound for all nonzero differences controls the normalized
diagonal at that very pair of primes. An unrestricted translation bound
controls the first moment of the large-prime centered indicator, which
in turn bounds its second moment together with the elementary density. -/
theorem fourPolar_diagonalFromAverages (difference : Claim.finiteTwoPrimeDifference)
    (K : Type) [Field K] [NumberField K] (n : ℕ)
    (hn : 10 ≤ n) {η C : ℝ} (loss : 0 ≤ η) (cp : 0 ≤ C) :
    ∃ U > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ I ∈ primeDyad K (B^(4/5:ℝ)),
      ∀ J ∈ primeDyad K (B^(6/5:ℝ)), ∀ F : Poly (𝓞 K) n,
        (∀ D : Finset (Vec (𝓞 K) n), (D : Set _) ⊆ shiftPool n I B → 0 ∉ D →
          (∑ h ∈ D, |corr F J B h|)/(B^(1/5:ℝ))^n ≤ C*B^((n:ℝ)-16/5+2*η)) →
        |corr F J B 0|/(B^(1/5:ℝ))^n ≤ U*B^((n:ℝ)-16/5+2*η) := by
  let M := (2:ℝ)^finrank ℚ K
  obtain ⟨k,kp,B₁,diff⟩ := fourPolar_globalDifference difference K n M (one_le_pow₀ (by norm_num))
  obtain ⟨d,dp,diagonal⟩ := fourPolar_diagonalFirstMoment K n
  let a := k*(C+d)
  let b := k*d
  let u := max 1 (a+b)
  have ap : 0 ≤ a := mul_nonneg kp.le (add_nonneg cp dp.le)
  have po : 0 < u+1 := by dsimp only [u]; linarith [le_max_left 1 (a+b)]
  refine ⟨d*(u+1),mul_pos dp po,max 1 B₁,?_⟩
  intro B high I small J large F rows
  obtain ⟨bo,high⟩ := max_le_iff.mp high
  have bp := zero_lt_one.trans_le bo
  let L := B^(1/5:ℝ)
  let N := B^n
  let H := L^n
  let Y := B^((n:ℝ)-16/5+2*η)
  let W := B^((n:ℝ)-6/5+η)
  have np : 0 ≤ N := pow_nonneg bp.le _
  have hp : 0 < H := pow_pos (Real.rpow_pos_of_pos bp _) _
  have wp : 0 < W := Real.rpow_pos_of_pos bp _
  have nexp : (10:ℝ) ≤ n := by exact_mod_cast hn
  have HH : H = B^((n:ℝ)/5) := by
    dsimp only [H,L]
    rw [←Real.rpow_mul_natCast bp.le]
    congr 1; ring
  have ratio : N/H ≤ W := by
    dsimp only [N,W]
    rw [HH,←Real.rpow_natCast B n,←Real.rpow_sub bp]
    exact Real.rpow_le_rpow_of_exponent_le bo (by linarith)
  have second : N*Y ≤ W^2 := by
    dsimp only [N,Y,W]
    rw [←Real.rpow_natCast B n,←Real.rpow_add bp,←Real.rpow_mul_natCast bp.le]
    exact Real.rpow_le_rpow_of_exponent_le bo (by push_cast; linarith)
  have den : B^((n:ℝ)-6/5) ≤ W :=
    Real.rpow_le_rpow_of_exponent_le bo (by linarith)
  have paid : W/H ≤ Y := by
    dsimp only [W,Y]
    rw [HH,←Real.rpow_sub bp]
    exact Real.rpow_le_rpow_of_exponent_le bo (by linarith)
  obtain ⟨f,rep,supp,cor⟩ := fourPolar_finiteWeight F J bo
  let E := |∑ x ∈ f.support, f x|
  let diag := |corr F J B 0|
  have diagBound : diag ≤ d*(E+W) :=
    ((congrArg abs (cor 0)).symm ▸ diagonal B bo J large F f rep supp).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl den) dp.le)
  obtain ⟨D,inside,pool,shift⟩ := diff B high I small
  have off := rows (D.erase 0) (fun _ h ↦ pool (Finset.mem_of_mem_erase h)) (Finset.notMem_erase 0 D)
  have global := shift f supp
  simp only [cor] at global
  have first : E^2 ≤ a*W^2+b*W*E := calc
    _ ≤ k*N*((∑ h ∈ D, |corr F J B h|)/H) := global
    _ ≤ k*N*(C*Y+diag/H) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg kp.le np)
      rw [←Finset.sum_erase_add _ _ inside,add_div]
      exact add_le_add off le_rfl
    _ = (k*C)*(N*Y)+k*(N/H)*diag := by ring
    _ ≤ (k*C)*W^2 + k*W*(d*(E+W)) := add_le_add
      (mul_le_mul_of_nonneg_left second (mul_nonneg kp.le cp))
      (mul_le_mul (mul_le_mul_of_nonneg_left ratio kp.le) diagBound (abs_nonneg _) (mul_nonneg kp.le wp.le))
    _ = _ := by dsimp [a,b]; ring
  have cap : E ≤ u*W := absorb_firstMoment wp ap first
  have estimate : diag ≤ (d*(u+1))*W :=
    (diagBound.trans (mul_le_mul_of_nonneg_left (add_le_add cap le_rfl) dp.le)).trans_eq (by ring)
  apply (div_le_div_of_nonneg_right estimate hp.le).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left paid (mul_nonneg dp.le po.le)

end DimensionGrowth
