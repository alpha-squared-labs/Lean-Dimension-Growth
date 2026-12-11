/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointShiftCertificate
public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool
import all DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftPrimeAveraging

/-! One degree-one prime for the original displacements in the polar pencil estimates in singular
codimension four. A fixed global certificate is avoided everywhere. Failure to preserve an
individual displacement is counted by averaging in that same prime pool. -/

public noncomputable section
open NumberField Filter MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Removing higher residue degrees from the retained dyad still leaves
a fixed positive multiple of Q / log Q primes, for any fixed number field. -/
theorem degreeOne_retainedPool (K : Type) [Field K] [NumberField K] {β H : ℝ}
    (hb : 0 < β) (hH : 0 < H) :
    ∀ᶠ B : ℝ in atTop, let Q := B^β
      ∀ z : 𝓞 K, z ≠ 0 → ((Ideal.span {z}).absNorm:ℝ) ≤ B^H →
        ∃ P : Finset (Ideal (𝓞 K)), (∀ J∈P, J∈primeDyad K Q ∧ J.absNorm.Prime ∧ z∉J) ∧
          Q/(32*Real.log Q) ≤ P.card := by
  obtain ⟨_,C,X₀,_,primes⟩ := numberFieldPrimeEstimates K
  let c := max 1 C
  have cp : 0<c := zero_lt_one.trans_le (le_max_left ..)
  have tiny := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).def
    (show 0<(32*c)⁻¹ by positivity)
  have growth := tendsto_rpow_atTop hb
  filter_upwards [growth.eventually tiny, growth.eventually_ge_atTop X₀,
    growth.eventually_gt_atTop 1, shiftPrime_retainedPool K hb hH] with B small large big pool
  intro Q z nz size
  have qp : 0<Q := zero_lt_one.trans big
  have lp : 0<Real.log Q := Real.log_pos big
  change ‖Real.log Q‖ ≤ (32*c)⁻¹ * ‖Q^(1/2:ℝ)‖ at small
  rw [←Real.sqrt_eq_rpow,Real.norm_of_nonneg lp.le,Real.norm_of_nonneg (Real.sqrt_nonneg Q)] at small
  have negligible : c*Real.sqrt Q ≤ Q/(32*Real.log Q) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc _ = (32*c*Real.sqrt Q)*Real.log Q := by ring
         _ ≤ (32*c*Real.sqrt Q)*((32*c)⁻¹*Real.sqrt Q) :=
           mul_le_mul_of_nonneg_left small (by positivity)
         _ = Real.sqrt Q*Real.sqrt Q := by field_simp
         _ = Q := Real.mul_self_sqrt qp.le
  obtain ⟨P,valid,lower⟩ := pool z nz size
  let good := P.filter (fun J ↦ J.absNorm.Prime)
  let bad := P.filter (fun J ↦ ¬J.absNorm.Prime)
  have sub : (bad:Set _) ⊆ {J ∈ primeDyad K Q | ¬J.absNorm.Prime} := by
    intro J hj
    change J ∈ P.filter (fun J ↦ ¬J.absNorm.Prime) at hj
    obtain ⟨inP,rest⟩ := Finset.mem_filter.mp hj
    exact ⟨(valid J inP).1,rest⟩
  have count := (primes Q large).2.2.1.subset sub
  have lost : (bad.card:ℝ) ≤ Q/(32*Real.log Q) := by
    simpa only [Set.ncard_coe_finset] using count.2.trans
      ((mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.sqrt_nonneg Q)).trans negligible)
  have split : (good.card:ℝ)+(bad.card:ℝ) = P.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s:=P) (p:=fun J ↦ J.absNorm.Prime)
  refine ⟨good,fun J hj ↦ ?_,?_⟩
  · obtain ⟨inP,prime⟩ := Finset.mem_filter.mp hj
    exact ⟨(valid J inP).1,prime,(valid J inP).2⟩
  · linarith only [lower,split,lost,show 2*(Q/(32*Real.log Q)) = Q/(16*Real.log Q) by ring]

/-- At a single degree-one large prime, at most O(L^n log Q / Q)
original shifts change their cubic, Hessian rank or midpoint dimension
tests. The prime can also avoid a prescribed global certificate. -/
theorem midpointShift_goodPrime (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, let L := B^(1/5:ℝ); let Q := B^(6/5:ℝ)
      ∀ (I : Ideal (𝓞 K)), I∈primeDyad K (B^(4/5:ℝ)) → ∀ (F : Poly (𝓞 K) n),
      F.totalDegree ≤ 3 → (∀ v, integralWidth (F.coeff v:K) (B^A)) →
      ∀ z : 𝓞 K, z ≠ 0 → ((Ideal.span {z}).absNorm:ℝ) ≤ B^A →
        ∃ J ∈ primeDyad K Q, J.absNorm.Prime ∧ J ≠ I ∧ z∉J ∧
          CardBound {h∈shiftPool (K:=K) n I B | ¬preservesPolarShift K F h J}
            (C*L^n*Real.log Q/Q) := by
  obtain ⟨d,certificate⟩ := midpointShift_certificate K n
  let H := max 1 (A*d)
  let r := ((3:ℝ)^Module.finrank ℚ K)^n
  let m := 32*(H/(6/5))
  have hp : 0<H := zero_lt_one.trans_le (le_max_left ..)
  have rp : 0<r := by dsimp [r]; positivity
  have mp : 0<m := by dsimp [m]; positivity
  obtain ⟨B₀,choose⟩ := eventually_atTop.mp <| ((eventually_ge_atTop (2:ℝ)).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).eventually_gt_atTop 2)).and
    (degreeOne_retainedPool K (by norm_num : (0:ℝ)<6/5) (zero_lt_one.trans_le hA))
  refine ⟨m*r,mul_pos mp rp,B₀,?_⟩
  intro B enough L Q I small F deg coeff z nz size
  obtain ⟨⟨two,sep⟩,pool⟩ := choose B enough
  have big : 1<B := by linarith
  have bp := zero_lt_one.trans big
  have lp : 1≤L := Real.one_le_rpow big.le (by norm_num)
  have qp : 1<Q := Real.one_lt_rpow big (by norm_num)
  have pq := zero_lt_one.trans qp
  have logpos := Real.log_pos qp
  obtain ⟨P,valid,many⟩ := pool z nz size
  have pn : 0<(P.card:ℝ) := (div_pos pq (by positivity)).trans_le many
  have width : B/I.absNorm ≤ L := by
    apply (div_le_iff₀ ((Real.rpow_pos_of_pos bp _).trans_le small.2.2.1)).mpr
    calc B = L*B^(4/5:ℝ) := by dsimp [L]; rw [←Real.rpow_add bp]; norm_num
         _ ≤ _ := mul_le_mul_of_nonneg_left small.2.2.1 (zero_le_one.trans lp)
  have bound := shiftPool_count n small.1 bp.le lp width
  let S := bound.1.toFinset
  let fails (h : Vec (𝓞 K) n) (J : Ideal (𝓞 K)) := ¬preservesPolarShift K F h J
  have widen : B ≤ B^A := by simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le big.le hA
  have mass := primeIncidence_sum S P fails (β := (6/5:ℝ)) (H := H) big (by norm_num)
    (fun J hj ↦ (valid J hj).1) (by
      intro h hh
      have box := (bound.1.mem_toFinset.mp hh).2
      have wh (i) : integralWidth (h i:K) (B^A) := ⟨box.1 i,fun v ↦ (box.2 i v).trans widen⟩
      obtain ⟨t,nt,st,keeps⟩ := certificate (B^A) (two.trans widen) F h deg coeff wh
      rw [←Real.rpow_mul_natCast bp.le] at st
      exact ⟨t,nt,st.trans (Real.rpow_le_rpow_of_exponent_le big.le (le_max_right ..)),
        fun J _ fail ↦ by_contra (fun out ↦ fail (keeps J out))⟩)
  let avg := (S.card:ℝ)*(H/(6/5))/P.card
  have divide : (S.card:ℝ)*(H/(6/5)) = ∑ _J ∈ P, avg := by
    rw [Finset.sum_const,nsmul_eq_mul]
    dsimp only [avg]; field_simp
  obtain ⟨J,inP,rare⟩ := Finset.exists_le_of_sum_le (Finset.card_pos.mp (Nat.cast_pos.mp pn))
    (mass.trans_eq divide)
  obtain ⟨dyad,degreeOne,avoid⟩ := valid J inP
  refine ⟨J,dyad,degreeOne,?_,avoid,?_⟩
  · rintro rfl
    have gap : 2*B^(4/5:ℝ)<Q := calc
      _ < B^(2/5:ℝ)*B^(4/5:ℝ) := mul_lt_mul_of_pos_right sep (Real.rpow_pos_of_pos bp _)
      _ = Q := by rw [←Real.rpow_add bp]; norm_num [Q]
    exact gap.not_ge (dyad.2.2.1.trans small.2.2.2)
  · have eq : {h∈shiftPool (K:=K) n I B | ¬preservesPolarShift K F h J} =
        (S.filter (fun h ↦ fails h J) : Set _) := by
      ext h; simp [S,fails]
    rw [eq]
    refine ⟨Finset.finite_toSet _,?_⟩
    rw [Set.ncard_coe_finset]
    have ns : (S.card:ℝ) ≤ r*L^n := by simpa only [S,←Set.ncard_eq_toFinset_card] using bound.2
    have inv : H/(6/5)/(P.card:ℝ) ≤ m*(Real.log Q/Q) := by
      apply (div_le_iff₀ pn).mpr
      calc _ = m*(Real.log Q/Q)*(Q/(32*Real.log Q)) := by dsimp [m]; field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_left many (mul_nonneg mp.le (div_nonneg logpos.le pq.le))
    have finalBound : avg ≤ m*r*L^n*Real.log Q/Q := calc
      avg = S.card*(H/(6/5)/(P.card:ℝ)) := by dsimp [avg]; ring
      _ ≤ (r*L^n)*(m*(Real.log Q/Q)) := mul_le_mul ns inv
        (div_nonneg (div_nonneg hp.le (by norm_num)) pn.le)
        (mul_nonneg rp.le (pow_nonneg (zero_le_one.trans lp) _))
      _ = _ := by ring
    convert rare.trans finalBound using 1
    apply congrArg (fun T : Finset (Vec (𝓞 K) n) ↦ (T.card:ℝ))
    ext h
    simp only [Finset.mem_filter]

end DimensionGrowth
