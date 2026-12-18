/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexBoxes
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.AbsoluteValue.Int

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.TransverseFlagWidths
public import DimensionGrowth.Sharp.ScaledMinors
import Mathlib.Tactic

/-! Exact endpoint. Adapted from TransverseFlagWidths. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpSeven

open NumberField

theorem stretchBound (K : Type) [Field K] [NumberField K]
    (n r : ℕ) (hr : 0 < r) :
    ∃ C ≥ (1:ℝ), ∀ (U : Submodule K (Vec K n)), finrank K U = r →
      ∃ b : Basis (Fin r) K U, ∀ a : ℕ, (a:ℝ)^finrank ℚ K ≤ relMinimum U 2 →
        ∀ (x : Point K n) (hx : x ∈ linearPoints U),
          Height.mulHeight (stretch a (b.equivFun ⟨x.rep, hx⟩)) ≤ C*x.mulHeight := by
  obtain ⟨a, _, balanced⟩ := balancedRepresentative K
  obtain ⟨m, _, product⟩ := minimaProduct_le_planeHeight K n
  let a' := max 1 a
  let m' := max 1 m
  let f := (r.factorial:ℝ)^(finrank ℚ K)
  have pa : 1 ≤ a' := le_max_left ..
  have pm : 1 ≤ m' := le_max_left ..
  have pf : 1 ≤ f := one_le_pow₀ (by exact_mod_cast r.factorial_pos)
  let A : ℝ := 2
  have hA : 1 ≤ A := by norm_num
  let C := f*a'*A^r*m'
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have pc : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, by unfold C; repeat' first | apply one_le_mul_of_one_le_of_one_le | assumption | apply one_le_pow₀, ?_⟩
  intro U rank
  obtain ⟨basis, box⟩ := relativeMinimumBasis U
  let b := basis.reindex (finCongr rank)
  have fits (i : Fin r) : (b i : Vec K n) ∈ integralBox K n (2*relMinimum U (i.val+1)) := by
    simpa only [b, Basis.reindex_apply, finCongr_symm, finCongr_apply, Fin.val_cast] using box ((finCongr rank).symm i)
  refine ⟨b,?_⟩
  intro l hl x hx
  let J := relMinimum U 1
  let p : U := ⟨x.rep, hx⟩
  let L (i : Fin r) := A*relMinimum U (i.val+1)
  have hJ : 1 ≤ J := relMinimum_one_le U (by decide) (by omega)
  have hp : 0 < planeHeight U := Height.mulHeight_pos _
  have small (i : Fin r) : J ≤ L i := by
    have h : J ≤ relMinimum U (i.val+1) := relMinimum_mono U (by omega) (by omega)
    exact h.trans (le_mul_of_one_le_left ((zero_le_one.trans hJ).trans h) hA)
  obtain ⟨s, ns, original⟩ := balanced n x
  have height : 1 ≤ x.mulHeight := by
    rw [← x.mk_rep, Projectivization.mulHeight_mk]
    exact Height.one_le_mulHeight _
  have wide : (s • x.rep) ∈ integralBox K n (a'*x.mulHeight) :=
    ⟨original.1, fun j v ↦ (original.2 j v).trans (mul_le_mul_of_nonneg_right (le_max_right ..) x.mulHeight_pos.le)⟩
  have nz : s • p ≠ 0 := smul_ne_zero ns (fun h ↦ x.rep_ne_zero (congrArg Subtype.val h))
  have unit (i) := hJ.trans (small i)
  have large (i : Fin r) (hi : i.val ≠ 0) : (l:ℝ)^finrank ℚ K ≤ L i := by
    have mu : relMinimum U 2 ≤ relMinimum U (i.val+1) := relMinimum_mono U (by omega) (by omega)
    exact (hl.trans mu).trans (le_mul_of_one_le_left ((zero_le_one.trans hJ).trans (relMinimum_mono U (by omega) (by omega))) hA)
  have bound := stretchHeight hr U b L (a'*x.mulHeight) l unit large fits
    (s • p) nz (one_le_mul_of_one_le_of_one_le pa height) wide
  have sm : stretch l (b.equivFun (s • p)) = s • stretch l (b.equivFun p) := by
    funext i
    rw [map_smul]
    simp only [stretch,Pi.smul_apply,smul_eq_mul]
    split <;> ring
  rw [sm, Height.mulHeight_smul_eq_mulHeight _ ns] at bound
  have budget := product U
  rw [rank] at budget
  have size : (∏ i, L i) ≤ A^r*(m'*planeHeight U) := by
    simp only [L, Finset.prod_mul_distrib, Fin.prod_const]
    exact mul_le_mul_of_nonneg_left (budget.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp.le)) (by positivity)
  apply (mul_le_mul_iff_left₀ hp).mp
  exact bound.trans ((mul_le_mul_of_nonneg_left size (show 0 ≤ f*(a'*x.mulHeight) by positivity)).trans_eq
    (by dsimp only [C]; ring))

def secondBox (r : ℕ) (X t : ℝ) : Vec ℝ r := fun i ↦ if i.val = 0 then X else t

set_option maxHeartbeats 600000 in
theorem secondMinimumBox (K : Type) [Field K] [NumberField K] (n r : ℕ) (hr : 0 < r) :
    ∃ C ≥ (1:ℝ), ∀ (U : Submodule K (Vec K n)), finrank K U = r →
      ∃ b : Basis (Fin r) K U, ∀ T ≥ (1:ℝ), T ≤ relMinimum U 2 →
        ∀ (x : Point K n) (hx : x ∈ linearPoints U), ∀ B ≥ x.mulHeight, ∃ s : Kˣ,
          (s:K) • b.equivFun ⟨x.rep,hx⟩ ∈ rectBox (secondBox r (C*B) (C*B/T)) := by
  obtain ⟨c,hc,coord⟩ := stretchBound K n r hr
  obtain ⟨d,hd,bal⟩ := balancedIntegralEntries K
  let k := finrank ℚ K
  have kp : 0 < k := finrank_pos
  have od : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  refine ⟨d*c*2^k,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd hc) od,?_⟩
  intro U rk
  obtain ⟨b,cap⟩ := coord U rk
  refine ⟨b,?_⟩
  intro T hT le x hx B hB
  have bp := x.mulHeight_pos.trans_le hB
  let m := T^((k:ℝ)⁻¹)
  have mp : 1 ≤ m := Real.one_le_rpow hT (by positivity)
  let a := ⌊m⌋₊
  have eq : m^k = T := Real.rpow_inv_natCast_pow (zero_le_one.trans hT) kp.ne'
  have small : (a:ℝ)^k ≤ T := (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by linarith)) _).trans_eq eq
  have big : T ≤ 2^k*(a:ℝ)^k := by
    have o : (1:ℝ) ≤ a := by exact_mod_cast Nat.le_floor (show (↑(1:ℕ):ℝ) ≤ m by simpa)
    rw [← mul_pow]
    exact eq.symm.le.trans (pow_le_pow_left₀ (by linarith) (by linarith [show m < (a:ℝ)+1 from Nat.lt_floor_add_one m]) _)
  let y := b.equivFun (⟨x.rep,hx⟩ : U)
  obtain ⟨s,hs⟩ := bal _ (stretch a y)
  have lim : d*Height.mulHeight (stretch a y) ≤ d*c*B :=
    (mul_le_mul_of_nonneg_left ((cap a (small.trans le) x hx).trans
      (mul_le_mul_of_nonneg_left hB (by positivity))) (by positivity)).trans_eq (by ring)
  refine ⟨s,fun i ↦ ?_⟩
  have base : integralWidth ((s:K)*y i) (d*Height.mulHeight (stretch a y)) := hs (false,i)
  refine ⟨base.1,fun v ↦ ?_⟩
  change v ((s:K)*y i)^k ≤ secondBox r _ _ i
  unfold secondBox
  split
  · exact ((base.2 v).trans lim).trans ((le_mul_of_one_le_right (by positivity) od).trans_eq (by ring))
  next nz =>
    have bound := ((hs (true,i)).2 v).trans lim
    simp only [stretch,nz,ne_eq,not_false_eq_true,and_self,ite_true] at bound
    rw [mul_left_comm,map_mul,v.map_natCast,mul_pow] at bound
    apply (le_div_iff₀ (zero_lt_one.trans_le hT)).mpr
    calc
      _ ≤ v ((s:K)*y i)^k*(2^k*(a:ℝ)^k) := mul_le_mul_of_nonneg_left big (pow_nonneg (apply_nonneg ..) _)
      _ = ((a:ℝ)^k*v ((s:K)*y i)^k)*2^k := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right bound (show 0 ≤ (2:ℝ)^k by positivity)).trans_eq (by ring)

end DimensionGrowth.SharpSeven
