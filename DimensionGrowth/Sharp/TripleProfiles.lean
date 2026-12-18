/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.RatioCover
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

/-! The cutoff repeats the third normal width six times. Both
successive ratios are summable after allowing first-row dilation. -/
@[expose] public noncomputable section
namespace DimensionGrowth.SharpSeven

theorem fitTriple {H : ℝ} {m : ℕ} (large : H < 2^m) (u v w : ℝ)
    (one : 1 ≤ u) (uv : u ≤ v) (vw : v ≤ w) (cap : u*v*w^6 ≤ H) :
    ∃ i j : Fin m, let x := (2:ℝ)^i.val
                   let y := (2:ℝ)^j.val
                   let t := (H/(x^7*y^6))^((8:ℝ)⁻¹)
                   1 ≤ t ∧ u ≤ 8*t ∧ v ≤ 8*t*x ∧ w ≤ 8*t*x*y := by
  have up := zero_lt_one.trans_le one
  have vp := up.trans_le uv
  have wp := vp.trans_le vw
  obtain ⟨i,lo,hi⟩ := exists_nat_pow_near ((one_le_div up).mpr uv) (by norm_num : (1:ℝ) < 2)
  obtain ⟨j,low,high⟩ := exists_nat_pow_near ((one_le_div vp).mpr vw) (by norm_num : (1:ℝ) < 2)
  let x := (2:ℝ)^i
  let y := (2:ℝ)^j
  have xo : 1 ≤ x := one_le_pow₀ (by norm_num)
  have yo : 1 ≤ y := one_le_pow₀ (by norm_num)
  have xp := zero_lt_one.trans_le xo
  have yp := zero_lt_one.trans_le yo
  have vl : x*u ≤ v := (le_div_iff₀ up).mp lo
  have wl : y*v ≤ w := (le_div_iff₀ vp).mp low
  have total : x^7*y^6*u^8 ≤ H := calc
    _ = u*(x*u)*(y*(x*u))^6 := by ring
    _ ≤ u*v*w^6 := by
      have le : y*(x*u) ≤ w := (mul_le_mul_of_nonneg_left vl yp.le).trans wl
      gcongr
    _ ≤ _ := cap
  have ph : x^7*y^6 ≤ H := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one)).trans total
  have ix : x ≤ H := (le_self_pow₀ xo (by decide : 7 ≠ 0)).trans
    ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ yo)).trans ph)
  have jy : y ≤ H := (le_self_pow₀ yo (by decide : 6 ≠ 0)).trans
    ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ xo)).trans ph)
  have ii : i < m := lt_of_not_ge fun h ↦ (ix.trans_lt large).not_ge
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)
  have jj : j < m := lt_of_not_ge fun h ↦ (jy.trans_lt large).not_ge
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)
  refine ⟨⟨i,ii⟩,⟨j,jj⟩,?_⟩
  let t := (H/(x^7*y^6))^((8:ℝ)⁻¹)
  have hp : 0 < H := xp.trans_le ix
  have tp : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have eq : t^8 = H/(x^7*y^6) := by
    simpa using Real.rpow_inv_natCast_pow (by positivity : 0 ≤ H/(x^7*y^6)) (by decide : 8 ≠ 0)
  have ut : u ≤ t := le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) tp.le (by
    rw [eq]; exact (le_div_iff₀' (by positivity)).mpr total)
  have vh : v ≤ 2*x*t := ((div_lt_iff₀ up).mp hi).le.trans
    (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left ut (by positivity))
  have wh : w ≤ 2*y*(2*x*t) := ((div_lt_iff₀ vp).mp high).le.trans
    (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left vh (by positivity))
  exact ⟨one.trans ut,by change u ≤ 8*t; linarith,
    vh.trans (by change 2*x*t ≤ 8*t*x; nlinarith),
    wh.trans (by change 2*y*(2*x*t) ≤ 8*t*x*y; linarith [show 0 ≤ x*y*t by positivity])⟩

set_option maxHeartbeats 800000 in
theorem tripleSum {α : Type*} {H C : ℝ} (hH : 1 ≤ H) (hc : 0 < C)
    (S : Set α) (parts : (Fin 3 → ℝ) → Set α)
    (fit : ∀ p ∈ S, ∃ u v w : ℝ, 1 ≤ u ∧ u ≤ v ∧ v ≤ w ∧ u*v*w^6 ≤ H ∧
      ∀ L : Fin 3 → ℝ, u ≤ L 0 → v ≤ L 1 → w ≤ L 2 → p ∈ parts L)
    (cost : ∀ L, 1 ≤ L 0 → Monotone L → CardBound (parts L) (C*L 0^3*L 1^5*L 2^8)) :
    CardBound S (C*8^16*H^2*2^2) := by
  obtain ⟨m,large⟩ := pow_unbounded_of_one_lt H (by norm_num : (1:ℝ) < 2)
  let I := Fin 2 → Fin m
  let r (i : I) (j : Fin 2) := (2:ℝ)^(i j).val
  let t (i : I) := (H/(r i 0^7*r i 1^6))^((8:ℝ)⁻¹)
  let W (i : I) : Fin 3 → ℝ := ![8*t i,8*t i*r i 0,8*t i*r i 0*r i 1]
  let A (i : I) := {p ∈ parts (W i) | 1 ≤ t i}
  let D := C*8^16*H^2
  have dp : 0 < D := by dsimp [D]; positivity
  have cover : S ⊆ ⋃ i : I, A i := by
    intro p hp
    obtain ⟨u,v,w,hu,hv,hw,cap,good⟩ := fit p hp
    obtain ⟨a,b,o,x,y,z⟩ := fitTriple large u v w hu hv hw cap
    exact Set.mem_iUnion.mpr ⟨![a,b],good _ x y z,o⟩
  have each (i : I) : CardBound (A i) (D*(∏ j, r i j)⁻¹) := by
    let x := r i 0
    let y := r i 1
    have xo : 1 ≤ x := one_le_pow₀ (by norm_num)
    have yo : 1 ≤ y := one_le_pow₀ (by norm_num)
    have xp := zero_lt_one.trans_le xo
    have yp := zero_lt_one.trans_le yo
    rw [Fin.prod_univ_two]
    change CardBound _ (D*(x*y)⁻¹)
    by_cases one : 1 ≤ t i
    case neg =>
      have empty : A i = ∅ := Set.eq_empty_of_forall_notMem fun _ h ↦ one h.2
      rw [empty]
      exact ⟨Set.finite_empty,by simp; positivity⟩
    have tp := zero_lt_one.trans_le one
    have mono : Monotone (W i) := by
      apply Fin.monotone_iff_le_succ.mpr
      intro j
      fin_cases j
      · exact le_mul_of_one_le_right (by change 0 ≤ 8*t i; positivity) xo
      · exact le_mul_of_one_le_right (by change 0 ≤ 8*t i*x; positivity) yo
    have c := cost (W i) (by change 1 ≤ 8*t i; linarith) mono
    have eq : t i^8 = H/(x^7*y^6) := by
      simpa using Real.rpow_inv_natCast_pow (by positivity : 0 ≤ H/(x^7*y^6)) (by decide : 8 ≠ 0)
    refine (c.subset (S:=A i) (fun _ h ↦ h.1)).weaken ?_
    change C*(8*t i)^3*(8*t i*x)^5*(8*t i*x*y)^8 ≤ _
    calc
      _ = C*8^16*(t i^8)^2*x^13*y^8 := by ring
      _ = D*(x*y)⁻¹/(y^3) := by rw [eq]; dsimp only [D]; field_simp
      _ ≤ _ := div_le_self (by positivity) (one_le_pow₀ yo)
  have fin := Set.finite_iUnion (fun i ↦ (each i).1)
  refine ⟨fin.subset cover,?_⟩
  calc
    _ ≤ ∑ i : I, ((A i).ncard:ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard cover fin).trans (Set.ncard_iUnion_le_of_fintype A)
    _ ≤ ∑ i : I, D*(∏ j, r i j)⁻¹ := Finset.sum_le_sum fun i _ ↦ (each i).2
    _ = D * ∑ i : I, (∏ j, r i j)⁻¹ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (SharpBox.ratioSeries _ _) dp.le

end DimensionGrowth.SharpSeven
