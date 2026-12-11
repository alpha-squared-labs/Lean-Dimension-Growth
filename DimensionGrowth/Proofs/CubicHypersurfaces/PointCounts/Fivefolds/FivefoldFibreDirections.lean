/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldHeavyFibres
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Actual affine differences in a heavy-coordinate fibre. Failing every
five-coordinate projection supplies two independent directions in the
three-variable fibre, or three in the four-variable fibre. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Select exactly r distinct coordinates detecting zero on a subspace
of dimension at most r, including a zero-dimensional subspace. -/
theorem detectingCoordinates {k : Type} [Field k] {n r : ℕ} (W : Submodule k (Vec k n))
    (low : finrank k W ≤ r) (cap : r ≤ n) :
    ∃ p : Fin r ↪ Fin n, ∀ x ∈ W, (∀ i, x (p i) = 0) → x = 0 := by
  classical
  let coord (i : Fin n) : Module.Dual k W := (LinearMap.proj i).comp W.subtype
  obtain ⟨ι,a,inj,span,li⟩ := exists_linearIndependent' k coord
  let := Finite.of_injective a inj
  let := Fintype.ofFinite ι
  have card : Fintype.card ι ≤ finrank k W := by simpa using li.fintype_card_le_finrank
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := Fin r) (by simpa using card.trans low)
  let cast := Fin.castLE cap
  obtain ⟨σ,extension⟩ := Equiv.Perm.exists_extending_pair (cast ∘ e) a ((Fin.castLE_injective cap).comp e.injective) inj
  let p : Fin r ↪ Fin n := ⟨σ ∘ cast,σ.injective.comp (Fin.castLE_injective cap)⟩
  refine ⟨p,?_⟩
  intro x hx zero
  let v : W := ⟨x,hx⟩
  let ev := Module.Dual.eval k W v
  have ker : Submodule.span k (Set.range (coord ∘ a)) ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change x (a i) = 0
    exact (congrArg x (extension i)).symm.trans (zero (e i))
  rw [span] at ker
  exact funext fun i ↦ ker (Submodule.subset_span (Set.mem_range_self i))

def fibreDifferenceSpan {k : Type} [Field k] {n m h : ℕ} (S : Set (Vec k n)) (y : Vec k n)
    (base : Fin m → Fin n) (top : Fin h → Fin n) : Submodule k (Vec k h) :=
  Submodule.span k ((fun z : Vec k n ↦ (z-y) ∘ top) '' {z ∈ S | z ∘ base = y ∘ base})

theorem distinguishedByFive_of_smallFibre {k : Type} [Field k] {m h r : ℕ}
    {S : Set (Vec k 7)} {w : Vec ℝ 7} {y : Vec k 7} (base : Fin m → Fin 7) (top : Fin h → Fin 7)
    (size : m+r = 5) (cap : r ≤ h) (cover : ∀ j, j ∈ Set.range base ∨ j ∈ Set.range top)
    (budget : ∀ p : Fin r ↪ Fin h, (∑ i, w (base i))+(∑ i, w (top (p i))) ≤ 5/2)
    (low : finrank k (fibreDifferenceSpan S y base top) ≤ r) : distinguishedByFive S w y := by
  obtain ⟨p,detect⟩ := detectingCoordinates _ low cap
  let e := finCongr size
  let choose := Fin.append base (top ∘ p) ∘ e.symm
  have bval (i : Fin m) : choose (e (i.castAdd r)) = base i := by simp [choose]
  have tval (i : Fin r) : choose (e (Fin.natAdd m i)) = top (p i) := by simp [choose]
  refine ⟨choose,?_,?_⟩
  · rw [← Equiv.sum_comp e (fun i ↦ w (choose i)),Fin.sum_univ_add (a := m) (b := r)]
    simpa only [bval,tval] using budget p
  intro z hz same
  have sameBase : z ∘ base = y ∘ base := funext fun i ↦ by
    simpa only [Function.comp_apply,bval] using congrFun same (e (i.castAdd r))
  have mem : (z-y) ∘ top ∈ fibreDifferenceSpan S y base top :=
    Submodule.subset_span ⟨z,⟨hz,sameBase⟩,rfl⟩
  have sameTop := detect _ mem (fun i ↦ sub_eq_zero.mpr (by
    simpa only [Function.comp_apply,tval] using congrFun same (e (Fin.natAdd m i))))
  funext i
  rcases cover i with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact congrFun sameBase j
  · exact sub_eq_zero.mp (congrFun sameTop j)

theorem sortedBlocks_cover {m h : ℕ} (σ : Equiv.Perm (Fin (m+h))) (j : Fin (m+h)) :
    j ∈ Set.range (fun i : Fin m ↦ σ (i.castAdd h)) ∨ j ∈ Set.range (fun i : Fin h ↦ σ (Fin.natAdd m i)) := by
  obtain ⟨i,rfl⟩ := σ.surjective j
  cases i using Fin.addCases with
  | left i => exact Or.inl ⟨i,rfl⟩
  | right i => exact Or.inr ⟨i,rfl⟩

theorem threeHeavy_fibreDirections {k : Type} [Field k] {S : Set (Vec k 7)} {y : Vec k 7}
    {w : Vec ℝ 7} {G : Poly k 7} (hom : G.IsHomogeneous 3) (rank : effective G = 7) (weights : normalWeights G w)
    (three : 1/2 < w (Tuple.sort w 4)) (mid : w (Tuple.sort w 3) ≤ 1/2) (collide : ¬ distinguishedByFive S w y) :
    let σ := Tuple.sort w
    2 ≤ finrank k (fibreDifferenceSpan S y (fun i : Fin 4 ↦ σ (i.castAdd 3)) (fun i : Fin 3 ↦ σ (Fin.natAdd 4 i))) := by
  intro σ
  let u := w ∘ σ
  have order : Monotone u := Tuple.monotone_sort w
  have triple : u 0+u 1+u 5 ≤ 1 := cubicPartial_weightTriple (m := 5) hom rank weights
  by_contra! low
  apply collide
  apply distinguishedByFive_of_smallFibre (r := 1) (fun i : Fin 4 ↦ σ (i.castAdd 3))
    (fun i : Fin 3 ↦ σ (Fin.natAdd 4 i)) (by decide) (by decide) (sortedBlocks_cover (m := 4) (h := 3) σ) _ (Nat.le_of_lt_succ low)
  intro p
  rw [Fin.sum_univ_four,Fin.sum_univ_one]
  change u 0+u 1+u 2+u 3+w (σ (Fin.natAdd 4 (p 0))) ≤ 5/2
  change 1/2 < u 4 at three
  change u 3 ≤ 1/2 at mid
  linarith [order (by decide : (4:Fin 7) ≤ 5),order (by decide : (2:Fin 7) ≤ 3),
    (weights.1 (σ (Fin.natAdd 4 (p 0)))).2]

theorem fourHeavy_fibreDirections {k : Type} [Field k] {S : Set (Vec k 7)} {y : Vec k 7}
    {w : Vec ℝ 7} {G : Poly k 7} (hom : G.IsHomogeneous 3) (rank : effective G = 7) (weights : normalWeights G w)
    (small : w (Tuple.sort w 2) ≤ 1/2) (collide : ¬ distinguishedByFive S w y) :
    let σ := Tuple.sort w
    3 ≤ finrank k (fibreDifferenceSpan S y (fun i : Fin 3 ↦ σ (i.castAdd 4)) (fun i : Fin 4 ↦ σ (Fin.natAdd 3 i))) := by
  intro σ
  let u := w ∘ σ
  have order : Monotone u := Tuple.monotone_sort w
  have triple : u 0+u 1+u 5 ≤ 1 := cubicPartial_weightTriple (m := 5) hom rank weights
  by_contra! low
  apply collide
  apply distinguishedByFive_of_smallFibre (r := 2) (fun i : Fin 3 ↦ σ (i.castAdd 4))
    (fun i : Fin 4 ↦ σ (Fin.natAdd 3 i)) (by decide) (by decide) (sortedBlocks_cover (m := 3) (h := 4) σ) _ (Nat.le_of_lt_succ low)
  intro p
  rw [Fin.sum_univ_three,Fin.sum_univ_two]
  change u 0+u 1+u 2+(u (Fin.natAdd 3 (p 0))+u (Fin.natAdd 3 (p 1))) ≤ 5/2
  have ne := p.injective.ne (by decide : (0:Fin 2) ≠ 1)
  have pair : (Fin.natAdd 3 (p 0) : Fin 7) ≤ 5 ∨ (Fin.natAdd 3 (p 1) : Fin 7) ≤ 5 := by
    by_contra! large
    apply ne
    apply Fin.ext
    change 5 < 3+(p 0).val ∧ 5 < 3+(p 1).val at large
    have := (p 0).isLt
    have := (p 1).isLt
    omega
  change u 2 ≤ 1/2 at small
  rcases pair with h | h
  · linarith [order h,show u (Fin.natAdd 3 (p 1)) ≤ 1 from (weights.1 _).2]
  · linarith [order h,show u (Fin.natAdd 3 (p 0)) ≤ 1 from (weights.1 _).2]

end DimensionGrowth
