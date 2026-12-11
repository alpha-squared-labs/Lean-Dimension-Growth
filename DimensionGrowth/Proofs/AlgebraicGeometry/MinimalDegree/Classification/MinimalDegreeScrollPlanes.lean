/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollLinearSpaces
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollRecognitionFromMinors
import all DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.CubicScrollBlocks
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! Classification of the projective linear spaces of dimension `d-1`
in the original embedding of a scroll of degree at least three.
Zero-degree blocks retain their actual vertex coordinates. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.ScrollBlocks

variable {k : Type} [Field k] {n r : ℕ} (a : Fin r → ℕ)
  (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k))

/-- In a spanning, proper irreducible scroll the number of blocks is the
projective dimension. -/
theorem blockNumber_eq_dimension [Infinite k] {S : Set (Vec k n)} {d : ℕ}
    (repr : S=zeroLocus k (vanishingIdeal k (scrollParameters a L)))
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤)
    (dim : affineDim S=↑(d+1)) (proper : d+1<n) : r=d := by
  let U := rulingPlane a L none
  let I := vanishingIdeal k S
  let J := vanishingIdeal k (U : Set (Vec k n))
  have sub : (U : Set (Vec k n))⊆S := by
    rw [repr]
    exact (rulingPlane_subset_parameters a L none).trans (zeroLocus_vanishingIdeal_le _)
  have closed : zeroLocus k I=S := by
    dsimp [I]; rw [repr]
    exact le_antisymm (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus _)) (zeroLocus_vanishingIdeal_le _)
  have le : I≤J := vanishingIdeal_anti_mono sub
  have ne : I≠J := by
    intro eq
    have su : S=(U : Set (Vec k n)) := closed.symm.trans ((congrArg (zeroLocus k) eq).trans (subspace_zeroLocus U))
    have top : U=⊤ := by simpa only [su,Submodule.span_eq] using span
    have univ : S=Set.univ := by rw [su,top,Submodule.top_coe]
    rw [univ,affineDim_univ] at dim
    exact (Nat.ne_of_gt proper) (by exact_mod_cast dim)
  obtain ⟨g,hg,ng⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne le ne)
  let _ : I.IsPrime := prime
  have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor le) (Ideal.Quotient.factor_surjective _)
    (mem_nonZeroDivisors_of_ne_zero (fun h ↦ ng (Ideal.Quotient.eq_zero_iff_mem.mp h)))
    (show Ideal.Quotient.factor le (Ideal.Quotient.mk I g)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hg)
  change affineDim (U : Set (Vec k n))+1≤affineDim S at drop
  rw [subspace_affineDim,rulingPlane_finrank,dim] at drop
  have one : r+1≤d+1 := by exact_mod_cast drop
  have ideals : vanishingIdeal k S=vanishingIdeal k (scrollParameters a L) := by
    rw [repr]
    exact le_antisymm (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le _)) (le_vanishingIdeal_zeroLocus _)
  have ds : affineDim S=affineDim (scrollParameters a L) :=
    congrArg (fun H : Ideal (Poly k n) ↦ ringKrullDim (Poly k n ⧸ H)) ideals
  have cap := affineDim_le_of_dimAtMost (scrollParameter_dimension a L)
  rw [←ds,dim] at cap
  have two : d+1≤r+1 := by exact_mod_cast cap
  omega

private theorem directrix_blocks {W : Submodule k (Vec k n)} (D : Directrix a L W)
    (rank : finrank k W=r) (degree : 3≤∑ i, a i) :
    ∃ j : Fin r, 2≤a j ∧ (∀ i, i≠D.pivot.1 → i≠j → a i=0) := by
  classical
  let P := Finset.univ.filter (fun i : Fin r ↦ a i≠0)
  have small : P.card≤2 := by
    have bound := D.finrank_le
    rw [rank] at bound
    have card := Fintype.card_subtype_compl (fun i : Fin r ↦ a i=0)
    rw [Fintype.card_subtype, Fintype.card_fin] at card
    change P.card=r-Fintype.card {i : Fin r // a i=0} at card
    omega
  have inP : D.pivot.1∈P := by simp [P,D.pivot_degree]
  have sum : (∑ i ∈ P,a i)=∑ i,a i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ ni
    simpa [P] using ni
  obtain ⟨j,hj⟩ : ∃ j,2≤a j := by
    by_contra! low
    have b := Finset.sum_le_sum (s:=P) (g:=fun _ ↦ 1) (fun i _ ↦ Nat.le_of_lt_succ (low i))
    rw [sum,Finset.sum_const,smul_eq_mul,mul_one] at b
    omega
  have jmem : j∈P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  have dj : D.pivot.1≠j := fun e ↦ by have h := D.pivot_degree; rw [e] at h; omega
  have inc : {D.pivot.1,j}⊆P := Finset.insert_subset inP (Finset.singleton_subset_iff.mpr jmem)
  have eq := Finset.eq_of_subset_of_card_le inc (by simpa [dj] using small)
  refine ⟨j,hj,fun i hi h ↦ ?_⟩
  by_contra ni
  have mem : i∈P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ni⟩
  simp [←eq,hi,h] at mem

/-- A transverse plane in the expected dimension on a scroll of degree
at least three consists of the vertex and the entire unique degree-one block.
The only other positive block has degree at least two. -/
theorem Directrix.maximalPlane {W : Submodule k (Vec k n)} (D : Directrix a L W)
    (rank : finrank k W=r) (degree : 3≤∑ i, a i) :
    ∃ j : Fin r, 2≤a j ∧ (∀ i, i≠D.pivot.1 → i≠j → a i=0) ∧
      W=(((LinearMap.proj j).comp L.toLinearMap).ker) := by
  classical
  obtain ⟨j,hj,others⟩ := directrix_blocks a L D rank degree
  have ne : D.pivot.1≠j := fun e ↦ by have h := D.pivot_degree; rw [e] at h; omega
  have sum : (∑ i,a i)=1+a j := by
    rw [←Finset.sum_subset (s₁:={D.pivot.1,j}) (Finset.subset_univ _) (fun i _ hi ↦
      others i (fun e ↦ hi (by simp [e])) (fun e ↦ hi (by simp [e])))]
    simp [ne,D.pivot_degree]
  let q := (LinearMap.proj j).comp L.toLinearMap
  have onto : Function.Surjective q := fun y ↦ ⟨L.symm (Pi.single j y),by simp [q]⟩
  have dim := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have amb := scrollAmbientRank a L
  rw [sum] at amb
  exact ⟨j,hj,others,Submodule.eq_of_le_of_finrank_eq (fun x hx ↦ D.block_zero j hj ⟨x,hx⟩)
    (rank.trans (show r=finrank k q.ker by omega))⟩

/-- For the MIN inner-projection image, a projective `(d−1)`-plane is a
member of the ruling or the unique vertex-extended directrix on a scroll
with exactly two positive blocks of degrees `1` and `n-d-1`. -/
theorem maximalPlane_classification [Infinite k] {d : ℕ} {S : Set (Vec k n)}
    (repr : S=zeroLocus k (vanishingIdeal k (scrollParameters a L)))
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤)
    (dim : affineDim S=↑(d+1)) (degree : d+3≤n)
    (W : Submodule k (Vec k n)) (rank : finrank k W=d) (sub : (W : Set (Vec k n))⊆S) :
    r=d ∧ ((∃ p, W=rulingPlane a L p) ∨
      ∃ (D : Directrix a L W) (j : Fin r), a D.pivot.1=1 ∧ 2≤a j ∧
        (∀ i, i≠D.pivot.1 → i≠j → a i=0) ∧ W=(((LinearMap.proj j).comp L.toLinearMap).ker) ∧
        ∀ p : Option k, finrank k ↥(W ⊓ rulingPlane a L p)+1=d) := by
  have count := blockNumber_eq_dimension a L repr prime span dim (by omega)
  refine ⟨count,?_⟩
  rw [repr] at sub
  rcases linearSpace_classification a L W sub with ruled | transverse
  · obtain ⟨p,hp⟩ := ruled
    exact Or.inl ⟨p,Submodule.eq_of_le_of_finrank_eq hp (by rw [rulingPlane_finrank,count,rank])⟩
  · let D := Classical.choice transverse
    have high : 3≤∑ i,a i := by have := scrollAmbientRank a L; omega
    obtain ⟨j,hj,rest,eq⟩ := Directrix.maximalPlane a L D (rank.trans count.symm) high
    exact Or.inr ⟨D,j,D.pivot_degree,hj,rest,eq,fun p ↦ (D.ruling_intersection p).trans rank⟩

end DimensionGrowth.ScrollBlocks
