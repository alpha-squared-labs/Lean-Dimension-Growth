/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointQuadraticBlock
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual

/-! The two linear-algebra steps for quadratic slices sharing a
geometric totally isotropic subspace. The rank bound persists in the
presence of an arbitrary complementary diagonal block. -/

public noncomputable section
open Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Projection of the image onto the first block has rank rank A.
Its kernel contains the image of B in the second block. -/
theorem endpointBlock_rank_lower {U T : Type*} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    [AddCommGroup T] [Module k T] [FiniteDimensional k T]
    (L : U × T →ₗ[k] U × T) (A : T →ₗ[k] U) (B : U →ₗ[k] T) (D : T →ₗ[k] T)
    (blocks : ∀ x y, L (x,y) = (A y,B x + D y)) :
    finrank k A.range + finrank k B.range ≤ finrank k L.range := by
  let P := (LinearMap.fst k U T).comp L.range.subtype
  have image : P.range = A.range := by
    ext u
    constructor
    · rintro ⟨⟨_,⟨⟨x,y⟩,rfl⟩⟩,rfl⟩
      exact ⟨y,congrArg Prod.fst (blocks x y).symm⟩
    · rintro ⟨y,rfl⟩
      exact ⟨⟨L (0,y),LinearMap.mem_range_self _ _⟩,congrArg Prod.fst (blocks 0 y)⟩
  let J := (LinearMap.inr k U T).comp B.range.subtype
  have inner (b : B.range) : J b ∈ L.range := by
    obtain ⟨x,hx⟩ := b.property
    exact ⟨(x,0),by simpa [J,hx] using blocks x 0⟩
  let N := J.codRestrict L.range inner
  let j := N.codRestrict P.ker fun b ↦ (show P (N b) = 0 from rfl)
  have inj : Function.Injective j := by
    intro x y eq
    exact Subtype.ext (congrArg (fun v : P.ker ↦ ((v : L.range) : U × T).2) eq)
  have inside := LinearMap.finrank_le_finrank_of_injective (f := j) inj
  have dimensions := P.finrank_range_add_finrank_ker
  rw [image] at dimensions
  omega

/-- For a symmetric quadratic slice with cross block M the polar rank
is at least twice the rank of M, over the splitting field. -/
theorem endpointQuadratic_crossRank {f h : ℕ} (M : Matrix (Fin f) (Fin h) k) (D : Mat k h)
    (L : Vec k f × Vec k h →ₗ[k] Vec k f × Vec k h)
    (blocks : ∀ x y, L (x,y) = (M *ᵥ y,Mᵀ *ᵥ x + D *ᵥ y)) :
    2*M.rank ≤ finrank k L.range := by
  simpa only [Matrix.finrank_range_mulVecLin,Matrix.rank_transpose,two_mul] using
    endpointBlock_rank_lower L M.mulVecLin Mᵀ.mulVecLin D.mulVecLin blocks

/-- A linear phase annihilating the quadratic radical has a stationary
point in the original field. This remains true for a singular matrix. -/
theorem endpointQuadratic_compatibility_iff {n : ℕ} (A : Mat k n) (symm : A.IsSymm) (v : Vec k n) :
    (∀ w, A *ᵥ w = 0 → dot v w = 0) ↔ ∃ x, A *ᵥ x = v := by
  let Q := dotProductEquiv k (Fin n)
  have sym (x y : Vec k n) : dot x (A *ᵥ y) = dot (A *ᵥ x) y := by
    change x ⬝ᵥ (A *ᵥ y) = (A *ᵥ x) ⬝ᵥ y
    rw [dotProduct_mulVec,←Matrix.mulVec_transpose,show Aᵀ = A from symm]
  constructor
  · intro compatible
    have h : Q v ∈ (LinearMap.ker A.mulVecLin).dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).mpr (fun w hw ↦ compatible w hw)
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h
    obtain ⟨g,hg⟩ := h
    let x := Q.symm g
    refine ⟨x,Q.injective ?_⟩
    apply LinearMap.ext
    intro y
    change dot (A *ᵥ x) y = dot v y
    rw [←sym]
    have eq := DFunLike.congr_fun hg y
    change g (A *ᵥ y) = dot v y at eq
    exact (congrArg (fun d : Module.Dual k (Vec k n) ↦ d (A *ᵥ y)) (Q.apply_symm_apply g)).trans eq
  · rintro ⟨x,rfl⟩ w hw
    rw [←sym,hw]
    exact dotProduct_zero _

end DimensionGrowth
