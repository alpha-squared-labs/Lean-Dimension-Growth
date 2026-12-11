/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSliceCompletion

/-! Dyadic Poisson completion of a finite Fourier table at one original shift.
The table, its constants and complexity are fixed before both prime ideals. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical SchwartzMap
namespace DimensionGrowth

theorem fourPolar_dyadicRowBudget {B Q : ℝ} (bo : 1≤B) (qp : 0≤Q) (upper : Q≤2*B^(6/5:ℝ))
    (table : List (ℝ × ℕ)) (e : ℝ) (cap : ∀ a∈table,0≤a.1 ∧ (6/5:ℝ)*a.1-a.2/5≤e) :
    (∑ a ∈ table.toFinset,Q^a.1*(B^(1/5:ℝ))^(-(a.2:ℤ))) ≤
      (∑ a ∈ table.toFinset,(2:ℝ)^a.1)*B^e := by
  have bp := zero_lt_one.trans_le bo
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a ha
  have nonneg := cap a (List.mem_toFinset.mp ha)
  have bound := Real.rpow_le_rpow qp upper nonneg.1
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Real.rpow_nonneg bp.le _)] at bound
  calc
    _ ≤ ((2:ℝ)^a.1*(B^(6/5:ℝ))^a.1)*(B^(1/5:ℝ))^(-(a.2:ℤ)) :=
      mul_le_mul_of_nonneg_right bound (zpow_nonneg (Real.rpow_nonneg bp.le _) _)
    _ = (2:ℝ)^a.1*B^((6/5:ℝ)*a.1-a.2/5) := by
      rw [mul_assoc,←Real.rpow_mul_intCast bp.le,←Real.rpow_mul bp.le,←Real.rpow_add bp]
      push_cast
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo nonneg.2) (by positivity)

theorem fourPolar_twistedSum_of_dyadicRows (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (m d : ℕ) (table : List (ℝ × ℕ)) (e : ℝ)
    (cap : ∀ a∈table,0≤a.1 ∧ (6/5:ℝ)*a.1-a.2/5≤e)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ,ℂ)) (A c : ℝ) (ao : 1≤A) :
    ∃ U ≥ (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (t : ℝ) (ht : 0<t), t^(finrank ℚ K)=B →
      ∀ (I J : Ideal (𝓞 K)) (_small : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ [Fintype (𝓞 K ⧸ J)] (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 → ∀ g : Vec (𝓞 K ⧸ J) m → ℂ,
        rows (singleFT ψ g) table d c → ∀ h : Vec (𝓞 K) m, (∀ i,h i∈I ∧ integralWidth (h i:K) (A*B)) →
        ∀ l : Vec (𝓞 K ⧸ J) m, let red := Ideal.Quotient.mk J
        ‖∑' x,shiftProduct b w t ht h x*(g (red ∘ x)*ψ (dot l (red ∘ x)))‖≤U*B^e := by
  let M := max A c
  have mo : 1≤M := ao.trans (le_max_left ..)
  obtain ⟨d',modulate⟩ := polarRows_modulate m d
  obtain ⟨u,up,complete⟩ := fixedShiftPoisson_of_rows budget K m d' table b w M mo
  let W := ∑ a ∈ table.toFinset,(2:ℝ)^a.1
  have wp : 0≤W := Finset.sum_nonneg fun a _ ↦ by positivity
  let T := (2:ℝ)^(finrank ℚ K)*M
  refine ⟨u*W,mul_nonneg up wp,max 2 (T+1),?_⟩
  intro B high t ht vol I J small big distinct
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ ψ nontriv g localRows h loc l red
  have two : 2≤B := (le_max_left ..).trans high
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  obtain ⟨primes,scale,_,low,upper,apart⟩ := twoPrime_dyadic_scales (M:=M) (θ:=1/5) bp
    (by norm_num;exact small) (by norm_num;exact big) distinct
    ((lt_add_one T).trans_le ((le_max_right ..).trans high))
  obtain ⟨S,classes,cover⟩ := localRows
  have data : rows (singleFT ψ g) table d M := by
    refine ⟨S,classes,?_⟩
    intro x
    obtain ⟨a,inTable,inside,cap⟩ := cover x
    exact ⟨a,inTable,inside,cap.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  have shift (i) : h i∈I ∧ integralWidth (h i:K) (M*B) :=
    ⟨(loc i).1,(loc i).2.1,fun v ↦ ((loc i).2.2 v).trans (mul_le_mul_of_nonneg_right (le_max_left ..) bp.le)⟩
  have bound := complete B t ht two vol I J big.1 small.1 primes scale low upper apart ψ nontriv h shift _
    (modulate _ ψ g table M data l)
  have price := fourPolar_dyadicRowBudget bo (Nat.cast_nonneg J.absNorm) big.2.2.2 table e cap
  exact (bound.trans (mul_le_mul_of_nonneg_left price up)).trans_eq (mul_assoc ..).symm


end DimensionGrowth
