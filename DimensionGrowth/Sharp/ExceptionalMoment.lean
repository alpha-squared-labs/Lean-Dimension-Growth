/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ProfileWeights
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
import Mathlib.Tactic

/-! A codimension c condition on all matrices spanning the counted subspaces
gives an exact first-minimum moment for every p > 0 with p+c below the rank. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth
open SharpBox

def Claim.sharpExceptionalMoment : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n r c g : ℕ) (p : ℝ), 0 < p → p + c < (r:ℝ)+1 →
    ∃ C > (0:ℝ), ∀ D ≥ (1:ℝ), ∀ T : Finset (Submodule K (Vec K (n+1))),
    (∀ U ∈ T, finrank K U = r+1 ∧ planeHeight U ≤ D) →
    ∀ V : Set (Vec (Alg K) ((r+1)*(n+1))), complexity V g →
    dimAtMost V (((r+1)*(n+1)-c:ℕ):ℤ) →
    (∀ z : Fin (r+1) → Vec K (n+1), LinearIndependent K z →
      Submodule.span K (Set.range z) ∈ T → geometricFrame z ∈ V) →
    ∑ U ∈ T, ((relMinimum U 1)^p)⁻¹ ≤ C*D^((n:ℝ)+1-(p+c)/(r+1))

set_option maxHeartbeats 1400000 in
theorem Result.sharpExceptionalMoment : Claim.sharpExceptionalMoment := by
  intro K _ _ n r c g p hp strict
  let s := (r:ℝ)+1-c
  have ps : p < s := by unfold s; linarith
  have cs : c ≤ r+1 := by exact_mod_cast (show (c:ℝ) ≤ r+1 by linarith)
  have cn := cs.trans (Nat.le_mul_of_pos_right (r+1) (Nat.succ_pos n))
  let a := (s-p)/(r+1)
  have ap : 0 < a := div_pos (sub_pos.mpr ps) (by positivity)
  let b := (2:ℝ)^a⁻¹
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) (by positivity)
  have bp := zero_lt_one.trans hb
  obtain ⟨G,hg,frames⟩ := grassmannFrame_count K g r n
  obtain ⟨M,hm,mins⟩ := latticeMinima K (n+1)
  have gp := zero_lt_one.trans_le hg
  have mp := zero_lt_one.trans_le hm
  let L := 2*b
  have lp : 0 < L := by unfold L; positivity
  let W := 2*(2:ℝ)^(s/p-1)⁻¹
  let A := G*(L^(r+1)*M)^n*L^s
  have hw : 0 < W := by unfold W; positivity
  have ha : 0 < A := by unfold A; positivity
  refine ⟨W*A*M^a*2^(r+1),by positivity,?_⟩
  intro D hd T space V cx dim inside
  have dp := zero_lt_one.trans_le hd
  let H := M*D
  have ho : 1 ≤ H := one_le_mul_of_one_le_of_one_le hm hd
  have ht := zero_lt_one.trans_le ho
  obtain ⟨m,large⟩ := pow_unbounded_of_one_lt H hb
  let I := Fin (r+1) → Fin m
  let R (j : I) (i : Fin (r+1)) := b^(j i).val
  let P (j : I) := ∏ i, R j i
  let X (j : I) := (H/P j)^((↑(r+1:ℕ):ℝ)⁻¹)
  let μ (U : Submodule K (Vec K (n+1))) (i : Fin (r+1)) := relMinimum U (i.val+1)
  have minimum (U) (hu : U ∈ T) : 1 ≤ μ U 0 ∧ (∀ i, μ U 0 ≤ μ U i) ∧ (∏ i, μ U i) ≤ H := by
    obtain ⟨rank,small⟩ := space U hu
    refine ⟨relMinimum_one_le U (by simp) (by simp [rank]),
      fun i ↦ relMinimum_mono U (by simp) (by omega),?_⟩
    have prod := (mins U).2.1
    rw [rank] at prod
    exact prod.trans (mul_le_mul_of_nonneg_left small mp.le)
  let test (j : I) U := ∀ i, R j i*μ U 0 ≤ μ U i ∧ μ U i ≤ b*R j i*μ U 0
  let S j := T.filter (test j)
  let w U := ((μ U 0)^p)⁻¹
  let E := W*(A*D^n)*H^a
  have ep : 0 < E := by dsimp only [E]; positivity
  have each (j : I) : ∑ U ∈ S j, w U ≤ E*(∏ i, (2:ℝ)^(j i).val)⁻¹ := by
    have unit (i) : 1 ≤ R j i := one_le_pow₀ hb.le
    have pp : 0 < P j := zero_lt_one.trans_le (Finset.one_le_prod₀ fun i _ ↦ unit i)
    have span (U) (hu : U ∈ S j) : 1 ≤ μ U 0 ∧ μ U 0 ≤ X j := by
      obtain ⟨mem,ok⟩ := Finset.mem_filter.mp hu
      obtain ⟨lo,_,cap⟩ := minimum U mem
      have prod : P j*(μ U 0)^(r+1) ≤ H := by
        rw [←Fin.prod_const,show P j = ∏ i, R j i from rfl,←Finset.prod_mul_distrib]
        exact (Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (zero_le_one.trans (unit i))
          (zero_le_one.trans lo)) (fun i _ ↦ (ok i).1)).trans cap
      refine ⟨lo,le_of_pow_le_pow_left₀ (n:=r+1) (by omega) (by unfold X; positivity) ?_⟩
      rw [show X j^(r+1) = H/P j from Real.rpow_inv_natCast_pow (by positivity) (by omega)]
      exact (le_div_iff₀ pp).mpr ((mul_comm ..).le.trans prod)
    rcases (S j).eq_empty_or_nonempty with empty|⟨U,hu⟩
    · rw [empty,Finset.sum_empty]; positivity
    have x1 := (span U hu).1.trans (span U hu).2
    have count (t : ℝ) (h : 1 ≤ t) (small : t ≤ X j) :
        (((S j).filter fun V ↦ μ V 0 ≤ t).card:ℝ) ≤ A*D^n*t^s := by
      have tp := zero_lt_one.trans_le h
      let B := (S j).filter fun V ↦ μ V 0 ≤ t
      let y (i) := L*t*R j i
      have one : R j 0 = 1 := (le_of_mul_le_mul_right
        (by simpa using ((Finset.mem_filter.mp hu).2 0).1 : R j 0*μ U 0 ≤ 1*μ U 0)
          (zero_lt_one.trans_le (span U hu).1)).antisymm (unit 0)
      have head : y 0 = L*t := by simp [y,one]
      have y1 : 1 ≤ y 0 := by rw [head]; exact one_le_mul_of_one_le_of_one_le (by unfold L; linarith) h
      have order i : y 0 ≤ y i := by rw [head]; exact le_mul_of_one_le_right (by positivity) (unit i)
      have mem V (hv : V ∈ (B : Set _)) : V ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
      have hits := frames (B : Set _) V c y cn y1 order cx dim (by
        intro V hv
        obtain ⟨inS,low⟩ := Finset.mem_filter.mp hv
        refine frame_of_minimumWidths V (space _ (mem V hv)).1 y (fun i ↦ ?_)
        have high := ((Finset.mem_filter.mp inS).2 i).2
        have top := high.trans (mul_le_mul_of_nonneg_left low (mul_nonneg bp.le (zero_le_one.trans (unit i))))
        exact (mul_le_mul_of_nonneg_left top (by norm_num : (0:ℝ) ≤ 2)).trans_eq
          (by unfold y L; ring)) (fun z iz hz ↦ inside z iz (mem _ hz))
      have prod : ∏ i, y i ≤ L^(r+1)*M*D := calc
        _ = L^(r+1)*(t^(r+1)*P j) := by
          unfold y P
          rw [Finset.prod_mul_distrib,Fin.prod_const,mul_pow,mul_assoc]
        _ ≤ L^(r+1)*((X j)^(r+1)*P j) := by gcongr
        _ = _ := by
          rw [show X j^(r+1) = H/P j from Real.rpow_inv_natCast_pow (by positivity) (by omega),
            div_mul_cancel₀ _ pp.ne']; unfold H; ring
      have cnt := hits.2
      rw [Set.ncard_coe_finset, head] at cnt
      refine cnt.trans ?_
      have power : (L*t)^(r+1)/(L*t)^c = L^s*t^s := by
        rw [←Real.mul_rpow lp.le tp.le,show s=((↑(r+1:ℕ):ℝ)-c) by unfold s; push_cast; ring,
          Real.rpow_sub (by positivity), Real.rpow_natCast, Real.rpow_natCast]
      rw [mul_div_assoc,power]
      have pos i : 0 ≤ y i := zero_le_one.trans (y1.trans (order i))
      calc
        _ ≤ G*(L^(r+1)*M*D)^n*(L^s*t^s) := by gcongr
        _ = _ := by rw [mul_pow _ D]; unfold A; ring
    have sum := profileSum (S j) (fun U ↦ μ U 0) p s (A*D^n) (X j) hp ps (by positivity) x1 span count
    refine sum.trans_eq ?_
    have power : X j^(s-p) = H^a / (∏ i, (2:ℝ)^(j i).val) := by
      have pe : (P j)^a = ∏ i, (2:ℝ)^(j i).val := by
        unfold P R
        rw [Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,
          ←Real.rpow_natCast_mul bp.le, mul_comm (↑(_ : ℕ):ℝ),Real.rpow_mul bp.le,Real.rpow_natCast,
          show b^a=2 from Real.rpow_inv_rpow (by norm_num) ap.ne']
      unfold X
      rw [←Real.rpow_mul (by positivity : 0 ≤ H/P j),Nat.cast_succ,inv_mul_eq_div,
        Real.div_rpow ht.le pp.le,show (s-p)/((r:ℝ)+1)=a from rfl,pe]
    rw [power]; unfold E W; ring
  calc
    _ ≤ ∑ j : I, ∑ U ∈ S j, w U := by
      unfold S
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro U hu
      obtain ⟨lo,order,cap⟩ := minimum U hu
      obtain ⟨j,hj⟩ := ratios hb large (μ U) lo order cap
      have pos : 0 ≤ w U := inv_nonneg.mpr (Real.rpow_nonneg (zero_le_one.trans lo) _)
      have testj : test j U := hj
      exact (ite_eq_left testj).symm.le.trans (Finset.single_le_sum
        (f:=fun k ↦ if test k U then w U else 0) (fun _ _ ↦ by split <;> [exact pos; exact le_rfl])
        (Finset.mem_univ j))
    _ ≤ ∑ j : I, E*(∏ i, (2:ℝ)^(j i).val)⁻¹ := Finset.sum_le_sum (fun j _ ↦ each j)
    _ ≤ E*2^(r+1) := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (ratioSeries _ _) ep.le
    _ = _ := by
      have eq : (n:ℝ)+1-(p+c)/(r+1) = (n:ℝ)+a := by unfold a s; field_simp; ring
      unfold E H
      rw [eq, Real.mul_rpow mp.le dp.le,Real.rpow_add dp, Real.rpow_natCast]; ring

end DimensionGrowth
