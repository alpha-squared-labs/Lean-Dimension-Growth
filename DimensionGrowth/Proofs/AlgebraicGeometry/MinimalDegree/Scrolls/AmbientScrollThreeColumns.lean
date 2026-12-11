/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollMinorIdeals
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import Mathlib.Algebra.MvPolynomial.Funext

/-! In codimension two the adjacent-column matrix supplied by the
scroll parametrization has exactly three columns, even in the presence
of vertex coordinates. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.ScrollBlocks

variable {k : Type} [Field k] [Infinite k] {r n : ℕ} (a : Fin r → ℕ)
variable (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k))

/-- On the open where the first fibre coordinate of a positive block
is nonzero, the first coordinates of all blocks and the next entry of
this block take all possible values. They are algebraically independent. -/
theorem parameter_dimension_lower {S : Set (Vec k n)} (inside : scrollParameters a L ⊆ S)
    (i₀ : Fin r) (positive : 0 < a i₀) : (r+1 : ℕ) ≤ affineDim S := by
  let j₁ : Fin (a i₀+1) := ⟨1,by omega⟩
  let h : Fin (r+1) → Poly k n := Fin.snoc (fun i ↦ entry a L ⟨i,0⟩) (entry a L ⟨i₀,j₁⟩)
  let I := vanishingIdeal k S
  let π := Ideal.Quotient.mkₐ k I
  apply independent_coordinates_le_dimension (k:=k) (x:=fun j ↦ π (h j))
  apply algebraicIndependent_iff.mpr
  intro f hf
  rw [←comp_aeval_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem] at hf
  have clear : X i₀.castSucc * f = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [map_mul,eval_X,map_zero]
    by_cases zero : y i₀.castSucc = 0
    · rw [zero,zero_mul]
    let t := y (Fin.last r) / y i₀.castSucc
    let w (i : Fin r) (j : Fin (a i+1)) := y i.castSucc * t^j.val
    have on : L.symm w ∈ scrollParameters a L := ⟨1,t,fun i ↦ y i.castSucc,fun i j ↦ by
      simp only [L.apply_symm_apply,one_pow,mul_one]; rfl⟩
    have atPoint := hf _ (inside on)
    change aeval (L.symm w) (aeval h f) = 0 at atPoint
    rw [comp_aeval_apply] at atPoint
    have coords : (fun j ↦ aeval (L.symm w) (h j)) = y := by
      funext j
      cases j using Fin.lastCases with
      | last =>
        simp [h,aeval_eq_eval,eval_entry,w,j₁,t]
        field_simp
      | cast i => simp [h,aeval_eq_eval,eval_entry,w]
    rw [coords] at atPoint
    exact mul_eq_zero_of_right _ atPoint
  exact (mul_eq_zero.mp clear).resolve_left (X_ne_zero _)

/-- The matrix of any codimension-two scroll in its original block
frame has three columns. In particular its minors span at most three
quadrics, with no restriction on the number of zero-length blocks. -/
theorem codimTwo_threeColumns {S : Set (Vec k n)} (wide : 2≤n) (dim : affineDim S=↑(n-2))
    (repr : S=zeroLocus k (vanishingIdeal k (scrollParameters a L))) : Fintype.card (Column a) = 3 := by
  obtain ⟨width,cap⟩ := scroll_blockDegreeBound wide dim a L repr
  have inside : scrollParameters a L ⊆ S := repr ▸ zeroLocus_vanishingIdeal_le _
  obtain ⟨i₀,pos⟩ : ∃ i, 0<a i := by
    by_contra! all
    have entire : S = Set.univ := Set.eq_univ_of_forall fun x ↦ inside ⟨1,1,fun i ↦ L x i 0,fun i j ↦ by
      have idx : j=0 := Fin.ext (by have := j.isLt; have := all i; omega)
      simp [idx]⟩
    rw [entire,affineDim_univ] at dim
    have : n=n-2 := by exact_mod_cast dim
    omega
  have low := parameter_dimension_lower a L inside i₀ pos
  rw [dim] at low
  have rank : r+1 ≤ n-2 := by exact_mod_cast low
  have total : (∑ i, a i) = 3 := by omega
  simpa only [Column,Fintype.card_sigma,Fintype.card_fin] using total

end DimensionGrowth.ScrollBlocks
