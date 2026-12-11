/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftEstimates

/-! Original finite-difference cost of the diagonal and the exceptional
translations on the very prime used by the nonopposite-scalar row. -/

public noncomputable section
open NumberField Module MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth

/-- In the branch with no short plane, the actual masked diagonal and
all nonzero differences reducing into D together use O(B^(n-16/5+η)).
Both masks may be chosen after the prime. H may be any finite subset
of the displacements used in the original finite difference. -/
theorem maskedShiftPair_discarded_budget (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n)
    (A W M c η : ℝ) (a1 : 1≤A) (w1 : 1≤W) (mp : 0<M) (cp : 0<c) (loss : 0<η) :
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, let L := B^(1/5:ℝ); let Q := B^(6/5:ℝ)
      ∀ (F : Poly (𝓞 K) n) (D : Submodule K (Vec K n)),
      let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → largeCoefficients f (A*B^(19/25:ℝ)) → shortFree f (A*B) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ (J : Ideal (𝓞 K)) (inJ : J∈primeDyad K Q), J≠I →
      letI : J.IsMaximal := inJ.2.1.isMaximal inJ.1
      letI := Ideal.Quotient.field J
      geoForm 3 (map (Ideal.Quotient.mk J) F) → shiftPrimeEstimates F D B A c I J →
      shiftBoxCongruences F J W B c →
        (∃ U ≤ D, finrank K U=2 ∧ relMinimum U 1*relMinimum U 2≤c*B ∧
          Real.sqrt (relMinimum U 1)*relMinimum U 2≤c*Real.sqrt B ∧ relMinimum U 2≤c*B) ∨
        ∀ (u v : Vec (𝓞 K) n →₀ ℝ),
          (∀ x∈v.support, (fun i ↦ (x i:K))∈integralBox K n (W*B)) →
          (∀ x, |u x|≤M*|integralCentered F J x|) → (∀ x, |v x|≤M*|integralCentered F J x|) →
          ∀ H : Finset (Vec (𝓞 K) n), (∀ h∈H, h∈shiftPool (K := K) n I B) →
            L^(-(n:ℤ))*(∑ h∈H.filter (inReduction D J), |finiteShiftPair u v h|) ≤
              C*B^((n:ℝ)-16/5+η) := by
  obtain ⟨k,kp,B₁,pointwise⟩ := maskedShiftPair_nonvertex K n (by omega) W M w1 mp
  obtain ⟨B₂,nonvertex⟩ := shiftPool_nonvertex K n A a1
  obtain ⟨B₃,large⟩ := eventually_atTop.mp (((eventually_ge_atTop (1:ℝ)).and
    ((Real.tendsto_log_atTop.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5))).eventually_ge_atTop 1)).and
    (shiftExceptional_exponents hn loss))
  let d := M^2*(c+((3:ℝ)^finrank ℚ K*W)^n)
  have dp : 0<d := by dsimp [d]; positivity
  refine ⟨2*d+3*(c*k),by positivity,max (max B₁ B₂) B₃,?_⟩
  intro B high L Q F D f geo coeff free I inI J inJ distinct
  let : J.IsMaximal := inJ.2.1.isMaximal inJ.1
  let := Ideal.Quotient.field J
  intro good estimates raw
  rcases estimates.2.2 with short | ⟨actual,_⟩
  · exact Or.inl short
  right
  intro u v support hu hv H inH
  obtain ⟨hb₁,hb₂⟩ := max_le_iff.mp (max_le_iff.mp high).1
  obtain ⟨⟨bo,logOne⟩,exps⟩ := large B (max_le_iff.mp high).2
  have bp := zero_lt_one.trans_le bo
  have lp : 0<L := Real.rpow_pos_of_pos bp _
  have qo : 1≤Q := Real.one_le_rpow bo (by norm_num)
  have qp := zero_lt_one.trans_le qo
  let R := H.filter (fun h ↦ h≠0 ∧ inReduction D J h)
  have discard (h) (mem : h∈R) : h∈shiftPool (K := K) n I B ∧ h≠0 ∧ inReduction D J h :=
    ⟨inH h (Finset.mem_filter.mp mem).1,(Finset.mem_filter.mp mem).2⟩
  have single h (mem : h∈R) : |finiteShiftPair u v h| ≤ k*B^((n:ℝ)-2) := by
    obtain ⟨pool,nz,_⟩ := discard h mem
    exact pointwise B hb₁ J inJ F h good (nonvertex B hb₂ F geo.1 coeff free I inI J inJ distinct h pool nz)
      u v support hu hv
  have mass := maskedShiftPair_exceptional_mass bp lp qp kp.le I J D u v actual estimates.1 R discard single
  have diag := maskedShiftPair_diagonal_of_raw F J bo w1 qo logOne inJ.2.2.1 mp.le raw u v support hu hv
  let e := (n:ℝ)-16/5+η
  obtain ⟨nonzero,zero⟩ := exps
  have zeroCost : L^(-(n:ℤ))*|finiteShiftPair u v 0| ≤ (2*d)*B^e := calc
    _ ≤ L^(-(n:ℤ))*(d*B^n*Real.log Q/Q) := mul_le_mul_of_nonneg_left diag (zpow_nonneg lp.le _)
    _ = d*(L^(-(n:ℤ))*(B^n*Real.log Q/Q)) := by ring
    _ ≤ d*(2*B^e) := mul_le_mul_of_nonneg_left zero dp.le
    _ = _ := by ring
  have nonzeroCost : L^(-(n:ℤ))*(∑ h∈R, |finiteShiftPair u v h|) ≤ (3*(c*k))*B^e := calc
    _ ≤ (c*k)*B^((n:ℝ)-2)*(L^(1-(n:ℝ))+Real.log Q/Q) := mass
    _ ≤ (c*k)*(3*B^e) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left nonzero (mul_nonneg cp.le kp.le)
    _ = _ := by ring
  have split : H.filter (inReduction D J) ⊆ insert 0 R := by
    intro h mem
    by_cases z : h=0
    · exact Finset.mem_insert.mpr (Or.inl z)
    · obtain ⟨inH,red⟩ := Finset.mem_filter.mp mem
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨inH,z,red⟩))
  have nzR : 0∉R := by simp [R]
  have sumLe := Finset.sum_le_sum_of_subset_of_nonneg split (f:=fun h ↦ |finiteShiftPair u v h|)
    (fun h _ _ ↦ abs_nonneg _)
  rw [Finset.sum_insert nzR] at sumLe
  exact (mul_le_mul_of_nonneg_left sumLe (zpow_nonneg lp.le _)).trans (by
    rw [mul_add,add_mul]
    exact add_le_add zeroCost nonzeroCost)

end DimensionGrowth
