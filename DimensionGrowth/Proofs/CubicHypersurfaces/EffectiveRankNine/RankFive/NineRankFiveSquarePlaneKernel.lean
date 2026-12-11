/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.BinaryMomentPolars
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentrePhase
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Differences of constant completed plane phases have two independent
quadratic constraints. The common tangent radical removes one more
dimension on projection to physical frequency. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineSquarePlane
variable {k : Type} [Field k]

def binaryValues (Q : Fin 6 → Poly k 2) (z : Vec k 2) : Vec k 6 := fun i ↦ eval z (Q i)

theorem binary_orthogonal_iff (Q : Fin 6 → Poly k 2) (hom : ∀ i,(Q i).IsHomogeneous 2)
    (u : Vec k 6) : (∀ z,u ⬝ᵥ binaryValues Q z=0) ↔ (binaryMomentRows Q)ᵀ *ᵥ u=0 := by
  let A := binaryMomentRows Q
  have read (z : Vec k 2) : u ⬝ᵥ binaryValues Q z=(Aᵀ *ᵥ u) ⬝ᵥ binaryMomentValue z := by
    rw [show binaryValues Q z=A *ᵥ binaryMomentValue z from funext (binaryMomentRows_eval Q hom z),dotProduct_mulVec,
      ←mulVec_transpose]
  constructor
  · intro zero
    let w := Aᵀ *ᵥ u
    have e (z : Vec k 2) : w 0*(z 0)^2+w 1*(z 0*z 1)+w 2*(z 1)^2=0 := by
      simpa [dotProduct,binaryMomentValue,Fin.sum_univ_three,w] using (read z).symm.trans (zero z)
    have e₀ : w 0=0 := by simpa using e ![1,0]
    have e₂ : w 2=0 := by simpa using e ![0,1]
    have e₁ : w 1=0 := by simpa [e₀,e₂] using e ![1,1]
    exact funext fun i ↦ by fin_cases i <;> assumption
  · intro dead z
    rw [read,show Aᵀ *ᵥ u=0 from dead,zero_dotProduct]

theorem flatDifferenceSpace [NeZero (2:k)] (M : Mat k 6) (L : Vec k 2 →ₗ[k] Vec k 6)
    (Q : Fin 6 → Poly k 2) (qh : ∀ i,(Q i).IsHomogeneous 2)
    (multi : 2≤finrank k (Submodule.span k (Set.range Q)))
    (a : Vec k 6) (na : a≠0) (ma : M *ᵥ a=0)
    (radL : ∀ z,a ⬝ᵥ L z=0) (radQ : ∀ z,a ⬝ᵥ binaryValues Q z=0) :
    ∃ D : Submodule k (Vec k 9),finrank k D≤4 ∧ ∀ (u : Vec k 6) (l : Vec k 3),
      (∀ z : Vec k 2,2*(Fin.tail l ⬝ᵥ z)=u ⬝ᵥ (L z+binaryValues Q z)) →
      Fin.append (M *ᵥ u) l∈D := by
  let N := (binaryMomentRows Q)ᵀ.mulVecLin.ker
  have rank := binaryMomentRows_rank Q qh multi
  have dims := (binaryMomentRows Q)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rank_transpose,finrank_fin_fun] at dims
  have dim : finrank k N≤4 := by dsimp only [N];omega
  let g (i : Fin 2) := (dotProductEquiv k (Fin 6) (L (Pi.single i 1))).comp N.subtype
  let pair := LinearMap.fst k N k
  let scalar := LinearMap.snd k N k
  let normal : (N × k) →ₗ[k] Vec k 3 := LinearMap.pi (Fin.cons scalar (fun i ↦ (2:k)⁻¹ • (g i).comp pair))
  let T := (splitEndpointCoordinates k 6 3).symm.toLinearMap.comp
    (((M.mulVecLin.comp N.subtype).comp pair).prod normal)
  let a' : N := ⟨a,(binary_orthogonal_iff Q qh a).mp radQ⟩
  have ka : (a',0)∈T.ker := by
    apply (splitEndpointCoordinates k 6 3).injective
    change (splitEndpointCoordinates k 6 3) ((splitEndpointCoordinates k 6 3).symm _)=(splitEndpointCoordinates k 6 3) 0
    rw [LinearEquiv.apply_symm_apply,map_zero]
    refine Prod.ext ma (funext fun i ↦ ?_)
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change (2:k)⁻¹*(L (Pi.single i 1) ⬝ᵥ a)=0
      rw [dotProduct_comm,radL,mul_zero]
  have nonzero : 0<finrank k T.ker := Submodule.one_le_finrank_iff.mpr (fun h ↦
    na (congrArg (fun s : N×k ↦ s.1.val) ((Submodule.mem_bot k).mp (h ▸ ka))))
  have dimension := T.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,Module.finrank_self] at dimension
  refine ⟨T.range,(show finrank k T.range≤4 by omega),?_⟩
  intro u l read
  have even (z : Vec k 2) : binaryValues Q (-z)=binaryValues Q z := by
    funext i
    simpa [binaryValues] using (qh i).eval_smul (-1:k) z
  have orth (z) : u ⬝ᵥ binaryValues Q z=0 := by
    have plus := read z
    have minus := read (-z)
    rw [map_neg,even,dotProduct_neg,dotProduct_add,dotProduct_neg] at minus
    rw [dotProduct_add] at plus
    exact (mul_eq_zero.mp (by linear_combination -plus-minus : 2*(u ⬝ᵥ binaryValues Q z)=0)).resolve_left (NeZero.ne _)
  let v : N := ⟨u,(binary_orthogonal_iff Q qh u).mp orth⟩
  refine ⟨(v,l 0),?_⟩
  apply (splitEndpointCoordinates k 6 3).injective
  change (splitEndpointCoordinates k 6 3) ((splitEndpointCoordinates k 6 3).symm _)=_
  rw [LinearEquiv.apply_symm_apply]
  have split : (splitEndpointCoordinates k 6 3) (Fin.append (M *ᵥ u) l)=(M *ᵥ u,l) := by
    exact Prod.ext (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _))
  rw [split]
  refine Prod.ext rfl (funext fun i ↦ ?_)
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change (2:k)⁻¹*(L (Pi.single i 1) ⬝ᵥ u)=l i.succ
    have h := read (Pi.single i 1)
    rw [dotProduct_single_one,dotProduct_add,orth,add_zero,dotProduct_comm u] at h
    rw [←h,inv_mul_cancel_left₀ (NeZero.ne (2:k))]
    rfl

end DimensionGrowth.NineSquarePlane
