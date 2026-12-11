/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBaseWeights
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The six-variable quotient in the count for cubic cones with base dimension at most four. Four
weights greater than one half would put four independent partials in the space of binary quadrics.
The actual quotient frame then gives the height of its kernel. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- In a full-rank cubic on six or more coordinates, the third lightest
weight is at most one half. Otherwise four independent partials would
all lie in the three-dimensional space of binary quadratic forms. -/
theorem cubic_thirdLightestWeight {k : Type} [Field k] {m : ℕ} {G : Poly k (m+6)} {w : Vec ℝ (m+6)}
    (hom : G.IsHomogeneous 3) (rank : effective G = m+6) (weights : normalWeights G w) :
    w (Tuple.sort w ⟨2,by omega⟩) ≤ 1/2 := by
  classical
  let σ := Tuple.sort w
  let first : Fin (m+6) := ⟨0,by omega⟩
  let second : Fin (m+6) := ⟨1,by omega⟩
  let third : Fin (m+6) := ⟨2,by omega⟩
  have sorted : Monotone (w ∘ σ) := Tuple.monotone_sort w
  change w (σ third) ≤ 1/2
  by_contra! heavy
  let top (i : Fin 4) := σ ⟨2+i.val,by omega⟩
  let P (i : Fin 4) := pderiv (top i) G
  let u (i : Fin (m+6)) : Fin (m+6) →₀ ℕ := Finsupp.single i 1
  let terms : Fin 3 → (Fin (m+6) →₀ ℕ) := ![u (σ first)+u (σ first), u (σ first)+u (σ second), u (σ second)+u (σ second)]
  let mono (i : Fin 3) := monomial (terms i) (1:k)
  have weightsum (j : Fin (m+6)) : (∑ l, ((u j) l:ℝ)*w l) = w j := by simp [u,Finsupp.single_apply]
  have light (i : Fin 4) (j l : Fin (m+6)) (le : w j + w l + w (top i) ≤ 1) :
      j = σ first ∨ j = σ second := by
    have hi : w (σ third) ≤ w (top i) := sorted (show third ≤ (⟨2+i.val,by omega⟩ : Fin (m+6)) by change 2 ≤ 2+i.val; omega)
    have low : σ.symm j < third := by
      by_contra! large
      have h := sorted large
      simp only [Function.comp_apply,Equiv.apply_symm_apply] at h
      linarith [(weights.1 l).1]
    have idx : σ.symm j = first ∨ σ.symm j = second := by
      have lt : (σ.symm j).val < 2 := low
      rcases (show (σ.symm j).val = 0 ∨ (σ.symm j).val = 1 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    exact idx.imp (fun h ↦ (σ.apply_symm_apply j).symm.trans (congrArg σ h))
      (fun h ↦ (σ.apply_symm_apply j).symm.trans (congrArg σ h))
  have support (i : Fin 4) (a : Fin (m+6) →₀ ℕ) (ha : a ∈ (P i).support) : ∃ h, a = terms h := by
    have deg : a.degree = 2 := by rw [Finsupp.degree_eq_weight_one]; exact hom.pderiv (mem_support_iff.mp ha)
    obtain ⟨j,b,ab,bd⟩ := split_degree_succ (d := 1) deg
    obtain ⟨l,c,bc,cd⟩ := split_degree_succ (d := 0) bd
    rw [(Finsupp.degree_eq_zero_iff c).mp cd,add_zero] at bc
    rw [bc] at ab
    have ne : (pderiv (top i) G).coeff a ≠ 0 := mem_support_iff.mp ha
    rw [coeff_pderiv] at ne
    have le := weights.2 _ (mem_support_iff.mpr (left_ne_zero_of_mul ne))
    rw [ab] at le
    change (∑ t, (((u j + u l + u (top i)) t : ℕ):ℝ)*w t) ≤ 1 at le
    simp only [Finsupp.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib,weightsum] at le
    have hl := light i l j (by linarith)
    rcases light i j l le with rfl | rfl <;> rcases hl with rfl | rfl
    · exact ⟨0,ab⟩
    · exact ⟨1,ab⟩
    · exact ⟨1,ab.trans (add_comm ..)⟩
    · exact ⟨2,ab⟩
  have incl : Submodule.span k (Set.range P) ≤ Submodule.span k (Set.range mono) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [(P i).as_sum]
    apply Submodule.sum_mem
    intro a ha
    obtain ⟨j,eq⟩ := support i a ha
    have mem := (Submodule.span k (Set.range mono)).smul_mem ((P i).coeff a)
      (Submodule.subset_span (Set.mem_range_self j))
    simpa only [mono,← eq,smul_monomial,smul_eq_mul,mul_one] using mem
  have ind : LinearIndependent k (fun i ↦ pderiv i G) := linearIndependent_iff_card_eq_finrank_span.mpr
    (by simpa only [Fintype.card_fin,Set.finrank,effective] using rank.symm)
  have four := finrank_span_eq_card (ind.comp top (fun i j eq ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val (σ.injective eq)))))
  have : Module.Finite k (Submodule.span k (Set.range mono)) :=
    Module.Finite.span_of_finite k (Set.finite_range mono)
  have le := (Submodule.finrank_mono incl).trans (finrank_range_le_card _)
  change finrank k (Submodule.span k (Set.range P)) = _ at four
  rw [four] at le
  simp at le

theorem sixVariableCubic_weightSum {k : Type} [Field k] {G : Poly k 6} {w : Vec ℝ 6}
    (hom : G.IsHomogeneous 3) (rank : effective G = 6) (weights : normalWeights G w) :
    (∑ i, w i) ≤ 7/2 := by
  classical
  let σ := Tuple.sort w
  have three : w (σ 0) + w (σ 1) + w (σ 4) ≤ 1 := cubicPartial_weightTriple (m := 4) hom rank weights
  have middle : w (σ 2) ≤ 1/2 := cubic_thirdLightestWeight (m := 0) hom rank weights
  rw [← Equiv.sum_comp σ w,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_four]
  change w (σ 0) + w (σ 1) + w (σ 2) + w (σ 3) + w (σ 4) + w (σ 5) ≤ 7/2
  linarith [(weights.1 (σ 3)).2,(weights.1 (σ 5)).2]

theorem sixVariableQuotient_vertexHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Poly K n} {G : Poly K 6} {w : Vec ℝ 6} {A : ℝ} (unit : 1 ≤ A)
    (geo : geoForm 3 F) (rank : effective F = 6) (frame : quotientFrame F A G w) :
    ∃ L : Vec K n →ₗ[K] Vec K 6, Function.Surjective L ∧ (∀ x, eval x F = eval (L x) G) ∧
      planeHeight (LinearMap.ker L) ≤ A*(A*coeffHeight F)^(7/2:ℝ) := by
  obtain ⟨L,sur,values,weights,height,_⟩ := frame
  have eq : F = linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback ..).symm
  have rk : effective G = 6 := (effective_le_variables G).antisymm (rank.symm.le.trans
    ((congrArg effective eq).le.trans (effective_pullback_le_effective L G)))
  have sum := sixVariableCubic_weightSum (surjectiveQuotient_geoForm L sur geo values).1 rk weights
  exact ⟨L,sur,values,height.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (one_le_mul_of_one_le_of_one_le unit (Height.one_le_mulHeight _)) sum) (zero_le_one.trans unit))⟩

end DimensionGrowth
