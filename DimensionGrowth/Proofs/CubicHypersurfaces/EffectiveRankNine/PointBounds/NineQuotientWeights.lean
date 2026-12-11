/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldHeavyPartials
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.LinearCubicQuotient
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Widths of a cubic on its nine-dimensional essential quotient. Four
independent partial derivatives cannot all be binary quadrics. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- With weights in increasing order the lightest, third lightest and
fourth heaviest have sum at most one. Otherwise all four heaviest
partials would be supported on the same three binary monomials. -/
theorem nineVariable_binaryPartialWeights {k : Type} [Field k] {G : Poly k 9} {w : Vec ℝ 9}
    (hom : G.IsHomogeneous 3) (rank : effective G = 9) (weights : normalWeights G w) :
    w (Tuple.sort w 0) + w (Tuple.sort w 2) + w (Tuple.sort w 5) ≤ 1 := by
  classical
  let σ := Tuple.sort w
  let u := w ∘ σ
  let top (i : Fin 4) := σ (Fin.natAdd 5 i)
  let P (i : Fin 4) := pderiv (top i) G
  let terms : Fin 3 → (Fin 9 →₀ ℕ) := ![quadraticMonomialIndex (σ 0) (σ 0),
    quadraticMonomialIndex (σ 0) (σ 1), quadraticMonomialIndex (σ 1) (σ 1)]
  let mono (i : Fin 3) := monomial (terms i) (1:k)
  have ordered : Monotone u := Tuple.monotone_sort w
  change u 0 + u 2 + u 5 ≤ 1
  by_contra! excess
  have light (p : Fin 4) (i j : Fin 9) (cost : w i+w j+w (top p) ≤ 1) :
      i=σ 0 ∨ i=σ 1 := by
    have high : u 5 ≤ w (top p) := ordered
      (show (5:Fin 9) ≤ Fin.natAdd 5 p by change 5 ≤ 5+p.val; omega)
    have below : (σ.symm i).val < 2 := by
      by_contra! above
      have orderedI := (ordered (show (2:Fin 9) ≤ σ.symm i from above)).trans_eq
        (congrArg w (σ.apply_symm_apply i))
      have orderedJ := (ordered (Fin.zero_le (σ.symm j))).trans_eq (congrArg w (σ.apply_symm_apply j))
      linarith
    rcases (show (σ.symm i).val=0 ∨ (σ.symm i).val=1 by omega) with h | h
    · exact Or.inl ((σ.apply_symm_apply i).symm.trans (congrArg σ (Fin.ext h)))
    · exact Or.inr ((σ.apply_symm_apply i).symm.trans (congrArg σ (Fin.ext h)))
  have incl : Submodule.span k (Set.range P) ≤ Submodule.span k (Set.range mono) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    rw [(P p).as_sum]
    apply Submodule.sum_mem
    intro a ha
    obtain ⟨i,j,eq,cost⟩ := cubicPartial_weightedPair hom weights (top p) a ha
    obtain ⟨l,hl⟩ : ∃ l, a=terms l := by
      have other := light p j i (by linarith)
      rcases light p i j cost with rfl | rfl <;> rcases other with rfl | rfl
      · exact ⟨0,eq⟩
      · exact ⟨1,eq⟩
      · exact ⟨1,eq.trans (add_comm ..)⟩
      · exact ⟨2,eq⟩
    have mem := (Submodule.span k (Set.range mono)).smul_mem ((P p).coeff a)
      (Submodule.subset_span (Set.mem_range_self (f:=mono) l))
    simpa only [mono,←hl,smul_monomial,smul_eq_mul,mul_one] using mem
  have ind : LinearIndependent k (fun i ↦ pderiv i G) := linearIndependent_iff_card_eq_finrank_span.mpr
    (by simpa only [Fintype.card_fin,Set.finrank,effective] using rank.symm)
  have four := finrank_span_eq_card (ind.comp top (σ.injective.comp (Fin.natAdd_injective 4 5)))
  have : Module.Finite k (Submodule.span k (Set.range mono)) := Module.Finite.span_of_finite k (Set.finite_range mono)
  have upper := (Submodule.finrank_mono incl).trans (finrank_range_le_card mono)
  change finrank k (Submodule.span k (Set.range P)) = _ at four
  rw [four] at upper
  norm_num at upper

/-- With no coordinate above one half the full kernel costs at most nine
halves. Otherwise a linear variable can be omitted and the remaining
eight widths cost at most five. -/
theorem nineVariableCubic_weightSplit {k : Type} [Field k] {G : Poly k 9} {w : Vec ℝ 9}
    (hom : G.IsHomogeneous 3) (rank : effective G=9) (weights : normalWeights G w) :
    (∑ i, w i) ≤ 9/2 ∨ ∃ p, G.degreeOf p=1 ∧ (∑ j ∈ Finset.univ.erase p, w j) ≤ 5 := by
  classical
  let σ := Tuple.sort w
  let u := w ∘ σ
  have ordered : Monotone u := Tuple.monotone_sort w
  by_cases light : u 8 ≤ 1/2
  · left
    calc
      _ ≤ ∑ _ : Fin 9, (1/2:ℝ) := Finset.sum_le_sum fun i _ ↦
        ((congrArg w (σ.apply_symm_apply i)).symm.trans_le
          (ordered (show σ.symm i ≤ (8:Fin 9) from Fin.le_last _))).trans light
      _ = _ := by norm_num
  right
  have pair : u 0+u 2+u 5 ≤ 1 := nineVariable_binaryPartialWeights hom rank weights
  have triple : u 0+u 1+u 7 ≤ 1 := cubicPartial_weightTriple (m:=7) hom rank weights
  have total : ∑ i,w i=u 0+u 1+u 2+u 3+u 4+u 5+u 6+u 7+u 8 := by
    rw [← Equiv.sum_comp σ w]
    simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
    rfl
  have erased : (∑ j ∈ Finset.univ.erase (σ 8), w j)+u 8=∑ j,w j :=
    Finset.univ.sum_erase_add w (Finset.mem_univ _)
  have unit (i : Fin 9) : u i ≤ 1 := (weights.1 _).2
  have nonneg : 0 ≤ u 0 := (weights.1 _).1
  exact ⟨σ 8,le_antisymm (heavyWeight_degreeOf_le_one weights (lt_of_not_ge light))
    (effective_degreeOf_pos rank _),by linarith [unit 3,unit 4,unit 6]⟩

end DimensionGrowth
