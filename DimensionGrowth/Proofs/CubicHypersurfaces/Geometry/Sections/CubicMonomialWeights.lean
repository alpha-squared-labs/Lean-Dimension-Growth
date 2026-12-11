/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Lattices
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Passing from the widths of the three factors of each cubic monomial
to normalized logarithmic weights on all essential variables. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem split_degree_succ {n d : ℕ} {a : Fin n →₀ ℕ} (h : a.degree = d+1) :
    ∃ i b, a = Finsupp.single i 1 + b ∧ b.degree = d := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr (show a ≠ 0 by rintro rfl; simp at h)
  obtain ⟨b, eq⟩ := le_iff_exists_add.mp (Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))
  refine ⟨i, b, eq, ?_⟩
  rw [eq, map_add, Finsupp.degree_single] at h
  omega

theorem cubic_exponent_triple {s : ℕ} {a : Fin s →₀ ℕ} (deg : a.degree = 3) :
    ∃ i j l : Fin s, a = Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single l 1 := by
  obtain ⟨i,b,eq,db⟩ := split_degree_succ (d := 2) deg
  obtain ⟨j,c,ec,dc⟩ := split_degree_succ (d := 1) db
  obtain ⟨l,z,endEq,dz⟩ := split_degree_succ (d := 0) dc
  rw [(Finsupp.degree_eq_zero_iff z).mp dz,add_zero] at endEq
  exact ⟨i,j,l,by rw [eq,ec,endEq,add_assoc]⟩

/-- Normalization preserves the original widths exactly. Full effective
rank guarantees that each variable occurs in some nonzero monomial. -/
theorem normalWeights_of_cubicProducts {k : Type} [Field k] {s : ℕ} (G : Poly k s)
    (hom : G.IsHomogeneous 3) (rank : effective G = s) (L : Vec ℝ s) (unit : ∀ i, 1 ≤ L i)
    {H : ℝ} (hH : 1 < H) (product : ∀ i j l : Fin s,
      G.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single l 1) ≠ 0 →
        L i * L j * L l ≤ H) :
    ∃ w : Vec ℝ s, normalWeights G w ∧ ∀ i, H^(w i) = L i := by
  classical
  let w (i : Fin s) := Real.log (L i) / Real.log H
  have lh := Real.log_pos hH
  have hp := zero_lt_one.trans hH
  have pos (i) : 0 ≤ w i := div_nonneg (Real.log_nonneg (unit i)) lh.le
  have width (i) : H^(w i) = L i := by
    rw [Real.rpow_def_of_pos hp, show Real.log H*w i = Real.log (L i) by dsimp only [w]; field_simp [lh.ne']]
    exact Real.exp_log (zero_lt_one.trans_le (unit i))
  have monomial (a) (ha : a ∈ G.support) : ∑ i, (a i:ℝ)*w i ≤ 1 := by
    have da : a.degree = 3 := by rw [Finsupp.degree_eq_weight_one]; exact hom (mem_support_iff.mp ha)
    obtain ⟨i,j,l,rfl⟩ := cubic_exponent_triple da
    have singleton (t : Fin s) : (∑ h, ((Finsupp.single t 1 : Fin s →₀ ℕ) h:ℝ)*w h) = w t := by
      simp [Finsupp.single_apply]
    simp only [Finsupp.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib,singleton]
    apply (Real.rpow_le_rpow_left_iff hH).mp
    rw [Real.rpow_add hp (w i + w j) (w l), Real.rpow_add hp, width, width, width, Real.rpow_one]
    exact product i j l (mem_support_iff.mp ha)
  have ind : LinearIndependent k (fun i ↦ pderiv i G) :=
    linearIndependent_iff_card_eq_finrank_span.mpr (by simpa only [Fintype.card_fin,Set.finrank,effective] using rank.symm)
  refine ⟨w,⟨fun i ↦ ⟨pos i,?_⟩,monomial⟩,width⟩
  have occurs : i ∈ G.vars := by
    by_contra h
    exact ind.ne_zero i (pderiv_eq_zero_of_notMem_vars h)
  obtain ⟨a,ha,hit⟩ := (mem_vars_iff_mem_support i).mp occurs
  have ha1 : (1:ℝ) ≤ a i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hit)
  exact ((le_mul_of_one_le_left (pos i) ha1).trans
    (Finset.single_le_sum (f := fun j ↦ (a j:ℝ)*w j) (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (pos j))
      (Finset.mem_univ i))).trans (monomial a ha)

end DimensionGrowth
