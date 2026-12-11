/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPencilDirections
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The terms of order zero and one in the two pencil coordinates.
The three heavy derivatives span the binary quadrics. This rules out
heavy variables in either term. Essential rank seven forces a nonzero
term before order two on all but at most one finite pencil member. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The multiplicity of a monomial along the common zero space of the
first two sorted coordinates. -/
def threeHeavyOrder (σ : Equiv.Perm (Fin 7)) (m : Fin 7 →₀ ℕ) : ℕ := m (σ 0) + m (σ 1)

private theorem order_add (σ : Equiv.Perm (Fin 7)) (m n : Fin 7 →₀ ℕ) :
    threeHeavyOrder σ (m+n) = threeHeavyOrder σ m + threeHeavyOrder σ n := by
  simp only [threeHeavyOrder,Finsupp.add_apply]; omega

private theorem order_single (σ : Equiv.Perm (Fin 7)) (i : Fin 7) :
    threeHeavyOrder σ (Finsupp.single i 1) = if i = σ 0 ∨ i = σ 1 then 1 else 0 := by
  have ne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  by_cases a : i = σ 0
  · simp [threeHeavyOrder,a,ne]
  by_cases b : i = σ 1
  · simp [threeHeavyOrder,b,ne.symm]
  · simp [threeHeavyOrder,a,b]

private theorem order_basis (σ : Equiv.Perm (Fin 7)) (p : Fin 3) :
    threeHeavyOrder σ (![quadraticMonomialIndex (σ 0) (σ 0), quadraticMonomialIndex (σ 0) (σ 1),
      quadraticMonomialIndex (σ 1) (σ 1)] p) = 2 := by
  fin_cases p <;> simp [quadraticMonomialIndex,order_add,order_single]

private theorem binary_span_order (σ : Equiv.Perm (Fin 7)) {Q : Poly k 7}
    (mem : Q ∈ Submodule.span k (Set.range (binaryQuadraticBasis k (σ 0) (σ 1))))
    {m : Fin 7 →₀ ℕ} (hm : m ∈ Q.support) : threeHeavyOrder σ m = 2 := by
  classical
  by_contra other
  rw [← Fintype.range_linearCombination] at mem
  obtain ⟨a,rfl⟩ := mem
  apply mem_support_iff.mp hm
  rw [Fintype.linearCombination_apply,coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  let v : Fin 3 → (Fin 7 →₀ ℕ) := ![quadraticMonomialIndex (σ 0) (σ 0),
    quadraticMonomialIndex (σ 0) (σ 1),quadraticMonomialIndex (σ 1) (σ 1)]
  have ne : v i ≠ m := fun eq ↦ other ((congrArg (threeHeavyOrder σ) eq).symm.trans (order_basis σ i))
  change (a i • monomial (v i) (1:k)).coeff m = 0
  simp [smul_monomial,coeff_monomial,ne]

private theorem binary_of_order_two (σ : Equiv.Perm (Fin 7)) {Q : Poly k 7}
    (hom : Q.IsHomogeneous 2) (order : ∀ m ∈ Q.support, 2 ≤ threeHeavyOrder σ m) :
    Q ∈ Submodule.span k (Set.range (binaryQuadraticBasis k (σ 0) (σ 1))) := by
  classical
  rw [Q.as_sum]
  apply Submodule.sum_mem
  intro m hm
  have deg : m.degree = 2 := by rw [Finsupp.degree_eq_weight_one]; exact hom (mem_support_iff.mp hm)
  obtain ⟨i,a,ma,da⟩ := split_degree_succ (d := 1) deg
  obtain ⟨j,b,ab,db⟩ := split_degree_succ (d := 0) da
  rw [(Finsupp.degree_eq_zero_iff b).mp db,add_zero] at ab
  rw [ab] at ma
  have cost := order m hm
  rw [ma,order_add,order_single,order_single] at cost
  have pair : (i = σ 0 ∨ i = σ 1) ∧ (j = σ 0 ∨ j = σ 1) := by split_ifs at cost <;> simp_all
  let indices : Fin 3 → (Fin 7 →₀ ℕ) :=
    ![quadraticMonomialIndex (σ 0) (σ 0),quadraticMonomialIndex (σ 0) (σ 1),quadraticMonomialIndex (σ 1) (σ 1)]
  obtain ⟨p,eq⟩ : ∃ p : Fin 3, m = indices p := by
    rcases pair with ⟨hi,hj⟩
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact ⟨0,ma⟩
    · exact ⟨1,ma⟩
    · exact ⟨1,ma.trans (add_comm ..)⟩
    · exact ⟨2,ma⟩
  have mem := (Submodule.span k (Set.range (binaryQuadraticBasis k (σ 0) (σ 1)))).smul_mem (Q.coeff m)
    (Submodule.subset_span (Set.mem_range_self (f := binaryQuadraticBasis k (σ 0) (σ 1)) p))
  change (Q.coeff m) • monomial (indices p) (1:k) ∈ _ at mem
  simpa only [smul_monomial,smul_eq_mul,mul_one,← eq] using mem

/-- Every supported term of order less than two is independent of the
three heavy variables. The assertion concerns the equation itself. -/
theorem threeHeavy_lowTermSupport [CharZero k] (G : Poly k 7) (σ : Equiv.Perm (Fin 7))
    (binary : threeHeavyBinarySystem G σ) (m : Fin 7 →₀ ℕ) (hm : m ∈ G.support)
    (low : threeHeavyOrder σ m ≤ 1) (j : Fin 3) : m (σ (Fin.natAdd 4 j)) = 0 := by
  classical
  let i := σ (Fin.natAdd 4 j)
  by_contra nonzero
  obtain ⟨b,eq⟩ := le_iff_exists_add.mp (Finsupp.single_le_iff.mpr
    (show 1 ≤ m i from Nat.one_le_iff_ne_zero.mpr nonzero))
  have mem : pderiv i G ∈ Submodule.span k (Set.range (binaryQuadraticBasis k (σ 0) (σ 1))) :=
    binary.le (Submodule.subset_span (Set.mem_range_self (f := fun j : Fin 3 ↦ pderiv (σ (Fin.natAdd 4 j)) G) j))
  have hit : b ∈ (pderiv i G).support := by
    apply mem_support_iff.mpr
    rw [coeff_pderiv,add_comm b,← eq]
    exact mul_ne_zero (mem_support_iff.mp hm) (by exact_mod_cast Nat.succ_ne_zero (b i))
  have value := binary_span_order σ mem hit
  rw [eq,order_add,value] at low
  omega

/-- If every cubic monomial had pencil order at least two, differentiating
in a middle coordinate would give a fourth independent binary quadric. -/
theorem threeHeavy_existsLowTerm (G : Poly k 7) (σ : Equiv.Perm (Fin 7)) (hom : G.IsHomogeneous 3)
    (rank : effective G = 7) (binary : threeHeavyBinarySystem G σ) :
    ∃ m ∈ G.support, threeHeavyOrder σ m ≤ 1 := by
  classical
  by_contra! order
  let top (i : Fin 3) := σ (Fin.natAdd 4 i)
  let p := fun i : Fin 7 ↦ pderiv i G
  have ind : LinearIndependent k p := linearIndependent_iff_card_eq_finrank_span.mpr
    (by simpa only [p,Fintype.card_fin,Set.finrank,effective] using rank.symm)
  have outside : σ 2 ∉ Set.range top := by
    rintro ⟨j,hj⟩
    have eq := congrArg Fin.val (σ.injective hj)
    change 4 + j.val = 2 at eq
    omega
  apply ind.notMem_span_image outside
  have image : p '' Set.range top = Set.range (fun i ↦ p (top i)) := (Set.range_comp p top).symm
  rw [image,show Submodule.span k (Set.range (fun i ↦ p (top i))) = _ from binary]
  apply binary_of_order_two σ (show (pderiv (σ 2) G).IsHomogeneous 2 from hom.pderiv)
  intro m hm
  have nz := mem_support_iff.mp hm
  change (pderiv (σ 2) G).coeff m ≠ 0 at nz
  rw [coeff_pderiv] at nz
  have h := order _ (mem_support_iff.mpr (left_ne_zero_of_mul nz))
  simpa [order_add,order_single] using (show 2 ≤ threeHeavyOrder σ (m+Finsupp.single (σ 2) 1) from h)

/-- The two coordinates on the common plane modulo the heavy directions. -/
def threeHeavyMiddle (σ : Equiv.Perm (Fin 7)) (i : Fin 2) : Fin 7 := σ ((Fin.natAdd 2 i).castAdd 3)

def threeHeavyMiddleExponent (σ : Equiv.Perm (Fin 7)) (m : Fin 7 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ m (threeHeavyMiddle σ i))

/-- The binary coefficient of the prescribed pencil monomial for its
constant or first-order term. Only these orders are used. -/
def threeHeavyPencilPart (G : Poly k 7) (σ : Equiv.Perm (Fin 7)) (a b : ℕ) : Poly k 2 :=
  ∑ m ∈ G.support, if m (σ 0) = a ∧ m (σ 1) = b then
    monomial (threeHeavyMiddleExponent σ m) (G.coeff m) else 0

theorem threeHeavyPencilPart_homogeneous [CharZero k] (G : Poly k 7) (σ : Equiv.Perm (Fin 7))
    (hom : G.IsHomogeneous 3) (binary : threeHeavyBinarySystem G σ) {a b : ℕ} (low : a+b ≤ 1) :
    (threeHeavyPencilPart G σ a b).IsHomogeneous (3-(a+b)) := by
  classical
  apply IsHomogeneous.sum
  intro m hm
  split_ifs with h
  · apply isHomogeneous_monomial
    have small : threeHeavyOrder σ m ≤ 1 := by simpa [threeHeavyOrder,h.1,h.2] using low
    have gone := threeHeavy_lowTermSupport G σ binary m hm small
    have total : (∑ i, m (σ i)) = 3 := by
      rw [Equiv.sum_comp,← Finsupp.degree_eq_sum,Finsupp.degree_eq_weight_one]
      exact hom (mem_support_iff.mp hm)
    rw [Fin.sum_univ_add (a := 4) (b := 3),Fin.sum_univ_four,Finset.sum_eq_zero (fun i _ ↦ gone i),add_zero] at total
    change m (σ 0)+m (σ 1)+m (σ 2)+m (σ 3) = 3 at total
    rw [Finsupp.degree_eq_sum,Fin.sum_univ_two]
    change m (σ 2)+m (σ 3) = _
    omega
  · exact isHomogeneous_zero _ _ _

private theorem lowTerm_coefficient [CharZero k] (G : Poly k 7) (σ : Equiv.Perm (Fin 7))
    (binary : threeHeavyBinarySystem G σ) (m : Fin 7 →₀ ℕ) (hm : m ∈ G.support) (small : threeHeavyOrder σ m ≤ 1) :
    (threeHeavyPencilPart G σ (m (σ 0)) (m (σ 1))).coeff (threeHeavyMiddleExponent σ m) = G.coeff m := by
  classical
  rw [threeHeavyPencilPart,coeff_sum,Finset.sum_eq_single m]
  · simp
  · intro n hn ne
    split_ifs with h
    · rw [coeff_monomial,ite_eq_right]; intro eq
      have middle (i : Fin 2) := DFunLike.congr_fun eq i
      have sn : threeHeavyOrder σ n ≤ 1 := by simpa [threeHeavyOrder,h.1,h.2] using small
      have tail (i : Fin 3) : n (σ (Fin.natAdd 4 i)) = m (σ (Fin.natAdd 4 i)) := by
        rw [threeHeavy_lowTermSupport G σ binary n hn sn,threeHeavy_lowTermSupport G σ binary m hm small]
      apply ne
      ext i
      obtain ⟨j,rfl⟩ := σ.surjective i
      fin_cases j
      · exact h.1
      · exact h.2
      · exact middle 0
      · exact middle 1
      · exact tail 0
      · exact tail 1
      · exact tail 2
    · simp
  · exact fun hn ↦ (hn hm).elim

/-- On the chart (t l,l), the first two coefficients are the fixed cubic
and the quadratic pencil t P₁₀ + P₀₁. If the cubic vanishes, at most one
finite slope has zero quadratic coefficient. -/
theorem threeHeavy_retainedPencilTerm [CharZero k] (G : Poly k 7) (σ : Equiv.Perm (Fin 7))
    (hom : G.IsHomogeneous 3) (rank : effective G = 7) (binary : threeHeavyBinarySystem G σ) :
    ∃ e : k, ∀ t ≠ e, threeHeavyPencilPart G σ 0 0 ≠ 0 ∨
      t • threeHeavyPencilPart G σ 1 0 + threeHeavyPencilPart G σ 0 1 ≠ 0 := by
  classical
  let P := threeHeavyPencilPart G σ
  by_cases cubic : P 0 0 ≠ 0
  · exact ⟨0,fun _ _ ↦ Or.inl cubic⟩
  have cubicZero : P 0 0 = 0 := not_ne_iff.mp cubic
  obtain ⟨m,hm,small⟩ := threeHeavy_existsLowTerm G σ hom rank binary
  have nz : P (m (σ 0)) (m (σ 1)) ≠ 0 := fun h ↦ mem_support_iff.mp hm
    (by rw [← lowTerm_coefficient G σ binary m hm small]; change (P _ _).coeff _ = 0; simp [h])
  change m (σ 0) + m (σ 1) ≤ 1 at small
  have pair : P 1 0 ≠ 0 ∨ P 0 1 ≠ 0 := by
    rcases (show (m (σ 0) = 0 ∧ m (σ 1) = 0) ∨ (m (σ 0) = 1 ∧ m (σ 1) = 0) ∨
      (m (σ 0) = 0 ∧ m (σ 1) = 1) by omega) with h | h | h
    · exact (nz (by simpa only [h.1,h.2] using cubicZero)).elim
    · exact Or.inl (by simpa only [h.1,h.2] using nz)
    · exact Or.inr (by simpa only [h.1,h.2] using nz)
  by_cases root : ∃ e : k, e • P 1 0 + P 0 1 = 0
  · obtain ⟨e,he⟩ := root
    refine ⟨e,fun t ne ↦ Or.inr (fun ht ↦ ?_)⟩
    have eq : (t-e) • P 1 0 = 0 := by
      rw [sub_smul,sub_eq_zero]
      exact add_right_cancel (ht.trans he.symm)
    have van := (smul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr ne)
    exact (pair.resolve_left (not_not_intro van)) (by simpa [van] using he)
  · exact ⟨0,fun t _ ↦ Or.inr (fun ht ↦ root ⟨t,ht⟩)⟩

end DimensionGrowth
