/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurvePrincipalDegree

/-! Assemble ordinary pointwise bounds into a principal-divisor inequality.
Every fixed branch of the simple fibre occurs on both sides with its own
multiplicity. Distinctness of the combined moving and fixed list permits
adding their separate lower bounds. -/

@[expose] public noncomputable section
open AlgebraicGeometry
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private lemma coefficient_point {X : Type*} [DecidableEq X] (x p : X) :
    (WeilDivisor.ofPoint x) p = if x = p then 1 else 0 := by
  by_cases h : x = p
  · subst p
    rw [if_pos rfl]
    exact WeilDivisor.coeff_ofPoint_self x
  · rw [if_neg h]
    exact WeilDivisor.coeff_ofPoint_of_ne (Ne.symm h)

/-- Summing the marked multiplicities gives a lower bound at every point,
including points outside the list. -/
theorem contactMultiplicity_sum_le {X ι : Type*} [DecidableEq X] [Fintype ι] (m : ι → X)
    (inj : Function.Injective m) (w : ι → ℤ) (v : X → ℤ) (p : X) (regular : 0 ≤ v p)
    (marked : ∀ i, w i ≤ v (m i)) :
    (∑ i, if m i = p then w i else 0) ≤ v p := by
  classical
  by_cases h : ∃ i, m i = p
  · obtain ⟨i,rfl⟩ := h
    simpa only [inj.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true] using marked i
  · have off (i) : m i ≠ p := fun e ↦ h ⟨i,e⟩
    simpa only [off,if_false,Finset.sum_const_zero] using regular

/-- If the numerator has the combined simple, double and fixed orders
at the finite places and its quotient is regular at the other places,
then the actual principal divisor bounds the moving zero divisor. -/
theorem ordinaryContact_divisor_lowerBound
    {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C] [DecidableEq (closedPoints C)] (dim : topologicalKrullDim C = 1)
    {ι κ : Type} [Fintype ι] [Fintype κ] (o x : closedPoints C) (b y : ι → closedPoints C)
    (fixed : κ → closedPoints C) (finitePlace : Set (closedPoints C)) (g h : C.functionField)
    (hg : g ≠ 0) (hh : h ≠ 0)
    (base : ∀ p ∈ finitePlace, C.ord h p.val =
      (if o = p then 1 else 0) + 2 * (∑ i, if b i = p then (1 : ℤ) else 0) +
        ∑ j, if fixed j = p then (1 : ℤ) else 0)
    (regular : ∀ p ∈ finitePlace, 0 ≤ C.ord g p.val)
    (away : ∀ p ∉ finitePlace, 0 ≤ C.ord (g / h) p.val)
    (moving : ∀ i : Option ι, Option.elim' x y i ∈ finitePlace)
    (distinct : Function.Injective (Sum.elim (Option.elim' x y) fixed))
    (first : 1 ≤ C.ord g x.val) (rest : ∀ i, 2 ≤ C.ord g (y i).val)
    (extra : ∀ j, 1 ≤ C.ord g (fixed j).val) :
    WeilDivisor.ofPoint x + 2 • ∑ i, WeilDivisor.ofPoint (y i) ≤
      WeilDivisor.ofPoint o + 2 • ∑ i, WeilDivisor.ofPoint (b i) +
        ordinaryClosedPrincipalDivisor C dim (Additive.ofMul (Units.mk0 (g / h) (div_ne_zero hg hh))) := by
  classical
  intro p
  let a := Additive.ofMul (Units.mk0 (g / h) (div_ne_zero hg hh))
  have coeff : (ordinaryClosedPrincipalDivisor C dim a) p = C.ord (g / h) p.val :=
    ordinaryClosedPrincipalDivisor_coeff C dim a p
  simp only [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.finsetSum_apply,coefficient_point,
    two_nsmul,← two_mul]
  rw [coeff]
  by_cases hp : p ∈ finitePlace
  · let m : Option ι ⊕ κ → closedPoints C := Sum.elim (Option.elim' x y) fixed
    let wt : Option ι ⊕ κ → ℤ := Sum.elim (Option.elim' 1 (fun _ ↦ 2)) (fun _ ↦ 1)
    have localBound : (∑ i, if m i = p then wt i else 0) ≤ C.ord g p.val := by
      apply contactMultiplicity_sum_le m distinct wt (fun t ↦ C.ord g t.val) p (regular p hp)
      rintro (i|j)
      · cases i with
        | none => exact first
        | some i => exact rest i
      · exact extra j
    rw [Fintype.sum_sum_type,Fintype.sum_option] at localBound
    have twice (i : ι) : (if y i = p then (2 : ℤ) else 0) = 2 * (if y i = p then 1 else 0) := by
      split <;> simp
    simp only [m,wt,Sum.elim_inl,Sum.elim_inr,Option.elim',twice,← Finset.mul_sum] at localBound
    rw [Scheme.ord_div _ hg hh,base p hp]
    omega
  · have nx : x ≠ p := fun e ↦ hp (e ▸ moving none)
    have ny (i : ι) : y i ≠ p := fun e ↦ hp (e ▸ moving (some i))
    simp only [nx,ny,if_false,Finset.sum_const_zero,mul_zero,add_zero]
    have pointNN (w : closedPoints C) : (0 : ℤ) ≤ if w = p then 1 else 0 := by split <;> decide
    exact add_nonneg (add_nonneg (pointNN _) (mul_nonneg (by decide) (Finset.sum_nonneg fun i _ ↦ pointNN _))) (away p hp)

end DimensionGrowth.EtaleCompactSections
