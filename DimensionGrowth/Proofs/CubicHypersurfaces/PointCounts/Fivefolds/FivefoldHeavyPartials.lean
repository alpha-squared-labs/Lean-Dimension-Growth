/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBaseWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.LinearCubicQuotient
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Classification of the weights that remain after the linear and
rectangular estimates in the nine-coordinate model of the count for cones over cubic fivefolds. The three
heavy partials span the *whole* binary quadratic space. Four heavy
partials force two strict inequalities on the three remaining widths. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

abbrev quadraticMonomialIndex {n : ℕ} (i j : Fin n) : Fin n →₀ ℕ :=
  Finsupp.single i 1 + Finsupp.single j 1

private def binaryIndices {n : ℕ} (i j : Fin n) : Fin 3 → (Fin n →₀ ℕ) :=
  ![quadraticMonomialIndex i i,quadraticMonomialIndex i j,quadraticMonomialIndex j j]

private def quadraticSpan (k : Type) [Field k] {n q : ℕ} (s : Fin q → (Fin n →₀ ℕ)) :
    Submodule k (Poly k n) := Submodule.span k (Set.range (fun l ↦ monomial (s l) (1:k)))

/-- A quadratic monomial of a partial is obtained by removing the
differentiated variable from an actual supported cubic monomial. -/
theorem cubicPartial_weightedPair {k : Type} [Field k] {n : ℕ} {G : Poly k n} {w : Vec ℝ n}
    (hom : G.IsHomogeneous 3) (weights : normalWeights G w) (p : Fin n) (a : Fin n →₀ ℕ)
    (ha : a ∈ (pderiv p G).support) :
    ∃ i j, a = Finsupp.single i 1 + Finsupp.single j 1 ∧ w i + w j + w p ≤ 1 := by
  have deg : a.degree = 2 := by rw [Finsupp.degree_eq_weight_one]; exact hom.pderiv (mem_support_iff.mp ha)
  obtain ⟨i,b,ab,db⟩ := split_degree_succ (d := 1) deg
  obtain ⟨j,c,bc,dc⟩ := split_degree_succ (d := 0) db
  rw [(Finsupp.degree_eq_zero_iff c).mp dc,add_zero] at bc
  rw [bc] at ab
  have coeff := mem_support_iff.mp ha
  rw [coeff_pderiv] at coeff
  have cost := weights.2 _ (mem_support_iff.mpr (left_ne_zero_of_mul coeff))
  have single (i : Fin n) : (∑ l, ((Finsupp.single i 1 : Fin n →₀ ℕ) l : ℝ)*w l) = w i := by
    simp [Finsupp.single_apply]
  rw [ab] at cost
  simp only [Finsupp.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib,single] at cost
  exact ⟨i,j,ab,cost⟩

private theorem partials_in_span {k : Type} [Field k] {n r q : ℕ} {G : Poly k n} {w : Vec ℝ n}
    (hom : G.IsHomogeneous 3) (weights : normalWeights G w) (top : Fin r → Fin n)
    (s : Fin q → (Fin n →₀ ℕ)) (cover : ∀ p i j, w i + w j + w (top p) ≤ 1 → ∃ l, quadraticMonomialIndex i j = s l) :
    Submodule.span k (Set.range (fun p ↦ pderiv (top p) G)) ≤ quadraticSpan k s := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  change pderiv (top p) G ∈ quadraticSpan k s
  rw [(pderiv (top p) G).as_sum]
  apply Submodule.sum_mem
  intro a ha
  obtain ⟨i,j,eq,h⟩ := cubicPartial_weightedPair hom weights _ _ ha
  obtain ⟨l,el⟩ := cover p i j h
  have mem := (quadraticSpan k s).smul_mem ((pderiv (top p) G).coeff a)
    (Submodule.subset_span (Set.mem_range_self (f := fun l ↦ monomial (s l) (1:k)) l))
  simpa only [← eq.trans el,smul_monomial,smul_eq_mul,mul_one] using mem

private theorem partials_rank {k : Type} [Field k] {n r : ℕ} {G : Poly k n} (rank : effective G = n)
    (top : Fin r → Fin n) (inj : Function.Injective top) :
    finrank k (Submodule.span k (Set.range fun p ↦ pderiv (top p) G)) = r := by
  have ind : LinearIndependent k (fun i ↦ pderiv i G) := linearIndependent_iff_card_eq_finrank_span.mpr
    (by simpa only [Fintype.card_fin,Set.finrank,effective] using rank.symm)
  exact (finrank_span_eq_card (ind.comp top inj)).trans (Fintype.card_fin _)

private theorem binary_pair {n : ℕ} (a b i j : Fin n) (hi : i = a ∨ i = b) (hj : j = a ∨ j = b) :
    ∃ l, quadraticMonomialIndex i j = binaryIndices a b l := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨1,add_comm ..⟩
  · exact ⟨2,rfl⟩

private theorem orderedFirstTwo (σ : Equiv.Perm (Fin 7)) (i : Fin 7) (hi : (σ.symm i).val < 2) :
    i = σ 0 ∨ i = σ 1 := by
  rcases (show (σ.symm i).val = 0 ∨ (σ.symm i).val = 1 by omega) with h | h
  · exact Or.inl ((σ.apply_symm_apply i).symm.trans (congrArg σ (Fin.ext h)))
  · exact Or.inr ((σ.apply_symm_apply i).symm.trans (congrArg σ (Fin.ext h)))

private theorem sortedSevenTotal (w : Vec ℝ 7) :
    let u := w ∘ Tuple.sort w
    ∑ i, w i = u 0+u 1+u 2+u 3+u 4+u 5+u 6 := by
  intro u
  rw [← Equiv.sum_comp (Tuple.sort w) w,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc,Fin.sum_univ_four]
  rfl

/-- The conclusion is expressed in the given coordinates of the quotient,
with sorting used only to select their indices. -/
def sevenVariableHeavyCases {k : Type} [Field k] (G : Poly k 7) (w : Vec ℝ 7) : Prop :=
  let σ := Tuple.sort w
  let u := w ∘ σ
  (1/2 < u 4 ∧ u 3 ≤ 1/2 ∧
    Submodule.span k (Set.range (fun i : Fin 3 ↦ pderiv (σ (Fin.natAdd 4 i)) G)) =
      Submodule.span k (Set.range (fun i : Fin 3 ↦ monomial
        (![quadraticMonomialIndex (σ 0) (σ 0),quadraticMonomialIndex (σ 0) (σ 1),quadraticMonomialIndex (σ 1) (σ 1)] i) (1:k)))) ∨
  (1/2 < u 3 ∧ u 1 < 1/4 ∧ u 0+u 2 < 1/2 ∧ u 0+u 1+u 2 < 3/4)

def sevenVariableHardCases {k : Type} [Field k] (G : Poly k 7) (w : Vec ℝ 7) : Prop :=
  let σ := Tuple.sort w
  let u := w ∘ σ
  (u 6 ≤ 1/2 ∧ 1/3 < u 5 ∧ G.degreeOf (σ 5) = 2 ∧ G.degreeOf (σ 6) = 2 ∧
    ∀ a ∈ G.support, a (σ 5)+a (σ 6) ≤ 2) ∨ sevenVariableHeavyCases G w

/-- Four independent derivatives cannot fit in a space spanned by three
monomials. Those three would be a common-variable family or a binary family
if either of the required width inequalities failed. -/
theorem sevenVariable_fourHeavyWeights {k : Type} [Field k] {G : Poly k 7} {w : Vec ℝ 7}
    (hom : G.IsHomogeneous 3) (rank : effective G = 7) (weights : normalWeights G w)
    (heavy : 1/2 < w (Tuple.sort w 3)) :
    let u := w ∘ Tuple.sort w
    u 1 < 1/4 ∧ u 0+u 2 < 1/2 ∧ u 0+u 1+u 2 < 3/4 := by
  classical
  intro u
  let σ := Tuple.sort w
  have sorted : Monotone u := Tuple.monotone_sort w
  change 1/2 < u 3 at heavy
  let top (p : Fin 4) := σ (Fin.natAdd 3 p)
  have inject : Function.Injective top := σ.injective.comp (Fin.natAdd_injective 4 3)
  have hr := partials_rank rank top inject
  have pre (i : Fin 7) : u (σ.symm i) = w i := congrArg w (σ.apply_symm_apply i)
  have less (p : Fin 4) (i j : Fin 7) (h : w i+w j+w (top p) ≤ 1) : w i+w j < 1/2 := by
    have order : u 3 ≤ w (top p) := sorted (show (3:Fin 7) ≤ Fin.natAdd 3 p by change 3 ≤ 3+p.val; omega)
    linarith
  have impossible (s : Fin 3 → (Fin 7 →₀ ℕ))
      (allowed : ∀ i j : Fin 7, w i+w j < 1/2 → ∃ l, quadraticMonomialIndex i j = s l) : False := by
    have incl := partials_in_span hom weights top s (fun p i j h ↦ allowed i j (less p i j h))
    have finite : Module.Finite k (quadraticSpan k s) := Module.Finite.span_of_finite k (Set.finite_range _)
    have le := (Submodule.finrank_mono incl).trans (finrank_range_le_card _)
    rw [hr] at le
    norm_num at le
  have small : u 1 < 1/4 := by
    by_contra! le
    let s (l : Fin 3) := quadraticMonomialIndex (σ 0) (σ (l.castAdd 4))
    apply impossible s
    intro i j pair
    have idx (i j : Fin 7) (hp : w i+w j < 1/2) : (σ.symm j).val < 3 := by
      by_contra! ge
      have order := (sorted (show (3:Fin 7) ≤ σ.symm j from ge)).trans_eq (pre j)
      linarith [(weights.1 i).1]
    have origin : i = σ 0 ∨ j = σ 0 := by
      by_contra! no
      have lower (h) (hh : h ≠ σ 0) : u 1 ≤ w h := by
        have ne : σ.symm h ≠ 0 := fun e ↦ hh ((σ.apply_symm_apply h).symm.trans (congrArg σ e))
        exact (sorted (Fin.pos_iff_ne_zero.mpr ne)).trans_eq (pre h)
      linarith [lower i no.1,lower j no.2]
    have other (j : Fin 7) (bound : (σ.symm j).val < 3) : ∃ l : Fin 3, j = σ (l.castAdd 4) := by
      refine ⟨⟨(σ.symm j).val,bound⟩,?_⟩
      exact (σ.apply_symm_apply j).symm
    rcases origin with hi | hj
    · obtain ⟨l,hl⟩ := other j (idx i j pair)
      exact ⟨l,by rw [hi,hl]⟩
    · obtain ⟨l,hl⟩ := other i (idx j i (by linarith))
      exact ⟨l,by rw [hj,hl]; exact add_comm ..⟩
  have sides : u 0+u 2 < 1/2 := by
    by_contra! le
    apply impossible (binaryIndices (σ 0) (σ 1))
    intro i j pair
    have binary (i j : Fin 7) (hp : w i+w j < 1/2) : i = σ 0 ∨ i = σ 1 := by
      apply orderedFirstTwo
      by_contra! ge
      have up := (sorted (show (2:Fin 7) ≤ σ.symm i from ge)).trans_eq (pre i)
      have lo := (sorted (Fin.zero_le (σ.symm j))).trans_eq (pre j)
      linarith
    exact binary_pair _ _ i j (binary i j pair) (binary j i (by linarith))
  exact ⟨small,sides,by linarith⟩

theorem sevenVariable_residualClassify {k : Type} [Field k] {G : Poly k 7} {w : Vec ℝ 7}
    (hom : G.IsHomogeneous 3) (rank : effective G = 7) (weights : normalWeights G w)
    (rect : 13/5 < (∑ i, w i)-2*w (Tuple.sort w 0))
    (linear : ∀ p, G.degreeOf p = 1 → 13/5 < ∑ j ∈ Finset.univ.erase p, w j) :
    sevenVariableHardCases G w := by
  classical
  let σ := Tuple.sort w
  let u := w ∘ σ
  have sorted : Monotone u := Tuple.monotone_sort w
  have total := sortedSevenTotal w
  change (∑ i, w i) = u 0+u 1+u 2+u 3+u 4+u 5+u 6 at total
  change 13/5 < (∑ i, w i)-2*u 0 at rect
  have triple : u 0+u 1+u 5 ≤ 1 := cubicPartial_weightTriple (m := 5) hom rank weights
  have erased (i : Fin 7) : (∑ j ∈ Finset.univ.erase (σ i), w j)+u i = ∑ j, w j :=
    Finset.univ.sum_erase_add w (Finset.mem_univ (σ i))
  by_cases light : u 6 ≤ 1/2
  · left
    have middle : 1/3 < u 5 := by
      linarith [sorted (by decide : (1:Fin 7) ≤ 5),sorted (by decide : (2:Fin 7) ≤ 5),
        sorted (by decide : (3:Fin 7) ≤ 5),sorted (by decide : (4:Fin 7) ≤ 5),
        show 0 ≤ u 0 from (weights.1 _).1]
    have binary (a) (ha : a ∈ G.support) : a (σ 5)+a (σ 6) ≤ 2 := by
      have ne : σ 5 ≠ σ 6 := fun e ↦ (by decide : (5:Fin 7) ≠ 6) (σ.injective e)
      let cost (i : Fin 7) := (a i:ℝ)*w i
      have pair := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({σ 5,σ 6} : Finset (Fin 7)))
        (f := cost) (fun i _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (weights.1 i).1)
      simp only [Finset.sum_pair ne] at pair
      have both : ((a (σ 5):ℝ) + a (σ 6))*u 5 ≤ 1 := calc
        _ ≤ cost (σ 5)+cost (σ 6) := by
          rw [add_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sorted (by decide : (5:Fin 7) ≤ 6)) (Nat.cast_nonneg _))
        _ ≤ _ := pair.trans (weights.2 a ha)
      by_contra! large
      have three : (3:ℝ) ≤ (a (σ 5):ℝ)+a (σ 6) := by exact_mod_cast large
      linarith [mul_le_mul_of_nonneg_right three (show 0 ≤ u 5 from (weights.1 _).1)]
    have degree (i : Fin 7) (hi : i = 5 ∨ i = 6) : G.degreeOf (σ i) = 2 := by
      have cap : G.degreeOf (σ i) ≤ 2 := degreeOf_le_iff.mpr fun a ha ↦ by
        rcases hi with rfl | rfl <;> have := binary a ha <;> omega
      have left : (∑ j ∈ Finset.univ.erase (σ i), w j) ≤ 5/2 := by
        rcases hi with rfl | rfl <;>
          linarith [erased 5,erased 6,sorted (by decide : (2:Fin 7) ≤ 5),sorted (by decide : (3:Fin 7) ≤ 5),
            sorted (by decide : (4:Fin 7) ≤ 5),sorted (by decide : (5:Fin 7) ≤ 6)]
      have ne : G.degreeOf (σ i) ≠ 1 := fun eq ↦ by linarith [linear _ eq]
      have pos := effective_degreeOf_pos rank (σ i)
      omega
    exact ⟨light,middle,degree 5 (Or.inl rfl),degree 6 (Or.inr rfl),binary⟩
  have degree := le_antisymm (heavyWeight_degreeOf_le_one weights (lt_of_not_ge light))
    (effective_degreeOf_pos rank (σ 6))
  have other := linear _ degree
  have sum6 := erased 6
  have heavy : 1/2 < u 4 := by
    linarith [sorted (by decide : (2:Fin 7) ≤ 4),sorted (by decide : (3:Fin 7) ≤ 4)]
  by_cases four : 1/2 < u 3
  · exact Or.inr (Or.inr ⟨four,sevenVariable_fourHeavyWeights hom rank weights four⟩)
  have binaryCost : 1 < u 0+u 2+u 4 := by linarith [show 0 ≤ u 0 from (weights.1 _).1,le_of_not_gt four]
  let top (p : Fin 3) := σ (Fin.natAdd 4 p)
  let s := binaryIndices (σ 0) (σ 1)
  have incl := partials_in_span hom weights top s (by
    intro p i j h
    have topCost : u 4 ≤ w (top p) := sorted (show (4:Fin 7) ≤ Fin.natAdd 4 p by change 4 ≤ 4+p.val; omega)
    have allowed (i j) (pair : w i+w j+w (top p) ≤ 1) : i = σ 0 ∨ i = σ 1 := by
      apply orderedFirstTwo
      by_contra! ge
      have pre (l : Fin 7) : u (σ.symm l) = w l := congrArg w (σ.apply_symm_apply l)
      have up := (sorted (show (2:Fin 7) ≤ σ.symm i from ge)).trans_eq (pre i)
      have lo := (sorted (Fin.zero_le (σ.symm j))).trans_eq (pre j)
      linarith
    exact binary_pair _ _ i j (allowed i j h) (allowed j i (by linarith)))
  have hr := partials_rank rank top (σ.injective.comp (Fin.natAdd_injective 3 4))
  have finite : Module.Finite k (quadraticSpan k s) := Module.Finite.span_of_finite k (Set.finite_range _)
  have dimS : finrank k (quadraticSpan k s) ≤ 3 :=
    (finrank_range_le_card (fun l ↦ monomial (s l) (1:k))).trans_eq (Fintype.card_fin 3)
  have eqSpan : Submodule.span k (Set.range fun p ↦ pderiv (top p) G) = quadraticSpan k s :=
    Submodule.eq_of_le_of_finrank_le incl (dimS.trans_eq hr.symm)
  exact Or.inr (Or.inl ⟨heavy,le_of_not_gt four,eqSpan⟩)

end DimensionGrowth
