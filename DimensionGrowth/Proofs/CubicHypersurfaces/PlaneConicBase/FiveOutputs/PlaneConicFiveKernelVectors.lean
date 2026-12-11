/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveFreeDescent
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite

/-! The kernel in the free coordinates on the chart with plane
coordinate one consists of the coefficients of a translated conic.
These coefficient vectors span all five outputs for a smooth conic. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

@[expose] def planeConicKernelVector (A : Mat k 3) (z : Vec k 3) : Vec k 5 :=
  Fin.cons 1 (Fin.cons (quad A z) ((-2:k) • (A*ᵥz)))

omit [CharZero k] in
theorem planeConicKernelVector_value (A : Mat k 3) (sym : A.IsSymm) (z : Vec k 3) (t : Vec k 4) :
    dot (planeConicKernelVector A z) (planeConicFiveValues A t)=quad A (Fin.tail t-t 0 • z) := by
  let y := Fin.tail t
  let s := t 0
  have inner : dot (planeConicKernelVector A z) (planeConicFiveValues A t)=
      quad A y+s^2*quad A z-2*s*(y ⬝ᵥ A*ᵥz) := by
    change (∑ i,planeConicKernelVector A z i*planeConicFiveValues A t i)=_
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [planeConicKernelVector,planeConicFiveValues,Fin.cons_zero,Fin.cons_succ,Pi.smul_apply,smul_eq_mul,one_mul]
    have terms : (∑ i : Fin 3, (-2*(A*ᵥz) i)*(s*y i))=(-2*s)*(y ⬝ᵥ A*ᵥz) := by
      rw [dotProduct,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    change quad A y+(quad A z*(s*s)+(∑ i : Fin 3, (-2*(A*ᵥz) i)*(s*y i)))=_
    rw [terms]
    ring
  rw [inner]
  change y ⬝ᵥ A*ᵥy+s^2*(z ⬝ᵥ A*ᵥz)-2*s*(y ⬝ᵥ A*ᵥz)=(y-s • z) ⬝ᵥ A*ᵥ(y-s • z)
  rw [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    smul_dotProduct,smul_dotProduct,sym.dotProduct_mulVec_comm (x:=z) (y:=y)]
  simp only [smul_eq_mul]
  ring

/-- Five parameter choices give a basis of free Hessian kernel vectors
modulo the vertex. The choices are made over the field of the frame. -/
theorem planeConicKernelVector_five (A : Mat k 3) (sym : A.IsSymm) (full : 3≤A.rank) :
    ∃ z : Fin 5 → Vec k 3,Submodule.span k (Set.range (fun i ↦ planeConicKernelVector A (z i)))=⊤ := by
  classical
  have active : ∃ y,quad A y≠0 := by
    by_contra! vanish
    have rigid := planeConicNoRadicalTranslation_of_rank A sym full (0:Poly k 4)
    have impossible := rigid 0 1 (mulVec_zero _) (fun y ↦ by simp [vanish])
    exact one_ne_zero impossible.2
  have onto : Function.Surjective A.mulVecLin := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_range_mulVecLin,finrank_fin_fun]
    exact le_antisymm (A.rank_le_card_width.trans_eq (Fintype.card_fin _)) full))
  have spans : Submodule.span k (Set.range (planeConicKernelVector A))=⊤ := by
    by_contra small
    obtain ⟨f,nf,inside⟩ := (Submodule.span k (Set.range (planeConicKernelVector A))).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr small)
    let a := (dotProductEquiv k (Fin 5)).symm f
    let b := Fin.tail (Fin.tail a)
    have vanish (z : Vec k 3) : a 0+a 1*quad A z-2*(b ⬝ᵥ (A*ᵥz))=0 := by
      have zero : f (planeConicKernelVector A z)=0 := inside (Submodule.subset_span (Set.mem_range_self z))
      rw [←(dotProductEquiv k (Fin 5)).apply_symm_apply f] at zero
      change a ⬝ᵥ (planeConicKernelVector A z)=0 at zero
      rw [dotProduct,Fin.sum_univ_succ,Fin.sum_univ_succ] at zero
      simp only [planeConicKernelVector,Fin.cons_zero,Fin.cons_succ,mul_one,Pi.smul_apply,smul_eq_mul] at zero
      have tail : (∑ i : Fin 3,b i*(-2*(A*ᵥz) i))=(-2)*(b ⬝ᵥ A*ᵥz) := by
        rw [dotProduct,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      change a 0+(a 1*quad A z+(∑ i : Fin 3,b i*(-2*(A*ᵥz) i)))=0 at zero
      rw [tail] at zero
      linear_combination zero
    have hd : a 0=0 := by simpa [quad,dot] using vanish 0
    have neg (z) : quad A (-z)=quad A z := by change (-z) ⬝ᵥ A*ᵥ(-z)=z ⬝ᵥ A*ᵥz;rw [mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg]
    have both (z) : a 1*quad A z=0 ∧ b ⬝ᵥ A*ᵥz=0 := by
      have pos := vanish z
      have minus := vanish (-z)
      rw [hd,zero_add] at pos
      rw [hd,zero_add,neg,mulVec_neg,dotProduct_neg] at minus
      exact ⟨by linear_combination (pos+minus)/2,by linear_combination (minus-pos)/4⟩
    obtain ⟨v,nv⟩ := active
    have second := (mul_eq_zero.mp (both v).1).resolve_right nv
    have tail : b=0 := by
      funext i
      obtain ⟨y,hy⟩ := onto (Pi.single i 1)
      change A*ᵥy=Pi.single i 1 at hy
      simpa [hy] using (both y).2
    have az : a=0 := by
      funext i
      cases i using Fin.cases with
      | zero => exact hd
      | succ i =>
        cases i using Fin.cases with
        | zero => exact second
        | succ j => exact congrFun tail j
    apply nf
    rw [←(dotProductEquiv k (Fin 5)).apply_symm_apply f,show (dotProductEquiv k (Fin 5)).symm f=0 from az,map_zero]
  obtain ⟨ι,u,_,span,ind⟩ := exists_linearIndependent' k (planeConicKernelVector A)
  let : Finite ι := ind.finite
  let := Fintype.ofFinite ι
  have card := finrank_span_eq_card ind
  rw [span,spans,finrank_top,finrank_fin_fun] at card
  let e := (Fintype.equivFinOfCardEq card.symm).symm
  refine ⟨u ∘ e,?_⟩
  have same : Set.range (fun i : Fin 5 ↦ planeConicKernelVector A ((u ∘ e) i))=Set.range (planeConicKernelVector A ∘ u) := by
    ext y
    exact ⟨fun ⟨i,eq⟩ ↦ ⟨e i,eq⟩,fun ⟨i,eq⟩ ↦ ⟨e.symm i,by simpa using eq⟩⟩
  rw [same,span,spans]

end DimensionGrowth
