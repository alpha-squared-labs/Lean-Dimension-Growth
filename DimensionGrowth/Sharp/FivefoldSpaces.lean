/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ContainedSpaces
public import DimensionGrowth.Sharp.CappedFourfold
public import DimensionGrowth.Sharp.LineBudget
import Mathlib.Tactic

/-! Short spaces in ambient dimension six. The 4/100 loss is spent
only on planes and three-spaces. Lines use an exact height induction. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpCaps

def Claim.quarticFivefoldSpaces : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (i : ℕ) (a : ℝ), 0 ≤ a → a ≤ 1 →
    (i:ℝ)+1+a*(4+4/100) ≤ 5 →
    ∃ A > (0:ℝ), ∀ F : Poly K 7, geoForm 4 F → ∀ B ≥ (2:ℝ),
      CardBound (atHeight {p | ∃ U ∈ flats F (i+1), planeHeight U ≤ B^a ∧ p ∈ linearPoints U} B)
        (A*B^5)

theorem Result.quarticFivefoldSpaces : Claim.quarticFivefoldSpaces := by
  intro K _ _ i a ha ax budget
  obtain ⟨H,hH,spaces⟩ := Result.quarticContainedSpaces K 5 (i+1) (by decide) (by omega)
    (4/100) (by norm_num)
  obtain ⟨c,hc,linear⟩ := linearSpacePoint_height_count K 7 i
  have cp := zero_lt_one.trans_le hc
  refine ⟨5*c*H,by positivity,?_⟩
  intro F geo B hb
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let D := B^a
  let A := H*D^(4/100:ℝ)
  have hd : 1 ≤ D := Real.one_le_rpow bo ha
  have dp := zero_lt_one.trans_le hd
  have ap : 0 < A := by dsimp [A]; positivity
  have count (R : ℝ) (hr : 1 ≤ R) (le : R ≤ D) :
      CardBound {U ∈ flats F (i+1) | planeHeight U ≤ R} (A*R^(4+1)) := by
    have rp := zero_lt_one.trans_le hr
    refine (spaces F geo R hr).weaken ?_
    rw [Real.rpow_add rp,Real.rpow_natCast]
    have bound := Real.rpow_le_rpow rp.le le (by norm_num : (0:ℝ) ≤ 4/100)
    dsimp only [A]
    rw [mul_right_comm H (D^(4/100:ℝ)),mul_assoc H]
    gcongr
  have total := count D hd le_rfl
  let T := total.1.toFinset
  have incl (x) : x ∈ T ↔ x ∈ flats F (i+1) ∧ planeHeight x ≤ D := total.1.mem_toFinset
  have num : (T.card:ℝ) ≤ A*D^5 := by
    rw [← Set.ncard_eq_toFinset_card _ total.1]
    exact total.2
  have sum := heightInitial 4 (by decide) ap planeHeight (fun _ ↦ Height.one_le_mulHeight _) _ D hd
    count T (fun _ hx ↦ (incl _).mp hx)
  have paid := sumCover T (fun U ↦ atHeight (linearPoints U) B)
    (fun U ↦ c*(B^i+B^(i+1)/planeHeight U))
    (fun U hu ↦ linear U ((incl U).mp hu).1.1 B bo)
  refine (paid.subset ?_).weaken ?_
  · rintro p ⟨⟨U,mem,small,hit⟩,height⟩
    exact ⟨U,(incl U).mpr ⟨mem,small⟩,hit,height⟩
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
  have le : D ≤ B := Real.rpow_le_self_of_one_le bo ax
  have cost : A*D^5*B^i ≤ A*D^4*B^(i+1) := by
    rw [show D^5 = D^4*D by ring,pow_succ B]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ D^4)) ap.le)
      (by positivity : 0 ≤ B^i)).trans_eq (by ring)
  have pow : B^(i+1)*D^4*D^(4/100:ℝ) ≤ B^5 := by
    rw [mul_assoc,←Real.rpow_ofNat D 4,←Real.rpow_add dp,←Real.rpow_natCast B (i+1)]
    dsimp only [D]
    rw [←Real.rpow_mul bp.le,←Real.rpow_add bp,←Real.rpow_ofNat B 5,Nat.cast_succ]
    exact Real.rpow_le_rpow_of_exponent_le bo budget
  calc
    _ ≤ c*(A*D^4*B^(i+1)+B^(i+1)*(4*A*D^4)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        ((mul_le_mul_of_nonneg_right num (by positivity : 0 ≤ B^i)).trans cost)
        (mul_le_mul_of_nonneg_left sum (by positivity))) cp.le
    _ = 5*c*H*(B^(i+1)*D^4*D^(4/100:ℝ)) := by dsimp only [A]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left pow (by positivity)

namespace SharpCaps

theorem removeFive (K : Type) [Field K] [NumberField K] (i : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (ax : a ≤ 1) (budget : (i:ℝ)+1+a*(4+4/100) ≤ 5)
    (power : (i:ℝ)+1-a = b*2) :
    ∃ A > (0:ℝ), ∃ C > (0:ℝ), ∀ F : Poly K 7, geoForm 4 F → ∀ B ≥ (2:ℝ),
      ∃ T : Set (Point K 7), CardBound T (A*B^5) ∧
        cap F (atHeight (hypersurface F) B \ T) (i+1) (C*B^b) := by
  obtain ⟨A,ha',low⟩ := Result.quarticFivefoldSpaces K i a ha ax budget
  obtain ⟨c,hc,linear⟩ := linearSpacePoint_height_count K 7 i
  have cp := zero_lt_one.trans_le hc
  refine ⟨A,ha',Real.sqrt (2*c),by positivity,?_⟩
  intro F geo B hb
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let T := atHeight {p | ∃ U ∈ flats F (i+1), planeHeight U ≤ B^a ∧ p ∈ linearPoints U} B
  refine ⟨T,low F geo B hb,?_⟩
  intro U dim van
  by_cases small : planeHeight U ≤ B^a
  · have empty : (atHeight (hypersurface F) B \ T) ∩ linearPoints U = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro p ⟨⟨mem,no⟩,hit⟩
      exact no ⟨⟨U,⟨dim,van⟩,small,hit⟩,mem.2⟩
    rw [empty]
    exact ⟨Set.finite_empty,by simp; positivity⟩
  refine ((linear U dim B bo).subset ?_).weaken ?_
  · exact fun _ h ↦ ⟨h.2,h.1.1.2⟩
  have x : B^i ≤ (B^b)^2 := by
    rw [← Real.rpow_natCast B i,←Real.rpow_mul_natCast bp.le,Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le bo (by linarith)
  have y : B^(i+1)/planeHeight U ≤ (B^b)^2 := by
    refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ B^(i+1)) (by positivity) (le_of_not_ge small)).trans_eq ?_
    rw [← Real.rpow_natCast B (i+1),←Real.rpow_sub bp,←Real.rpow_mul_natCast bp.le,Nat.cast_ofNat,Nat.cast_succ,power]
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_left (add_le_add x y) cp.le).trans_eq (by ring)

end SharpCaps
end DimensionGrowth
