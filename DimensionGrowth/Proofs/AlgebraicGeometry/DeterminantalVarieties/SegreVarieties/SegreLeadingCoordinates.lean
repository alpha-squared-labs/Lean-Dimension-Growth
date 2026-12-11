/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreLeadingBilinear
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicMatrixGraph
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Row and column changes put a rank-one linear functional in the
upper left corner while preserving the actual Segre locus. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem segreFirstCoordinate {n : ℕ} (f : Dual k (Vec k (n+1))) (nf : f≠0) :
    ∃ E : Vec k (n+1) ≃ₗ[k] Vec k (n+1),∀ z,f (E z)=z 0 := by
  obtain ⟨v,one⟩ := (LinearMap.surjective_iff_ne_zero.mpr nf) 1
  have dim := Dual.finrank_ker_add_one_of_ne_zero nf
  rw [finrank_fin_fun] at dim
  let b := finBasisOfFinrankEq k f.ker (show finrank k f.ker=n by omega)
  let tail := LinearMap.funLeft k k (@Fin.succ n)
  let h : Dual k (Vec k (n+1)) := LinearMap.proj 0
  let T := h.smulRight v + (f.ker.subtype.comp b.equivFun.symm.toLinearMap).comp tail
  have value (z) : T z=z 0 • v + (b.equivFun.symm (Fin.tail z)).val := rfl
  have lead (z) : f (T z)=z 0 := by
    rw [value,map_add,map_smul,one,LinearMap.mem_ker.mp (b.equivFun.symm (Fin.tail z)).property]
    simp
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun z hz ↦ by
    have z0 : z 0=0 := (lead z).symm.trans (hz ▸ map_zero f)
    rw [value,z0,zero_smul,zero_add] at hz
    have tz : Fin.tail z=0 := b.equivFun.symm.map_eq_zero_iff.mp (Subtype.ext hz)
    funext i
    cases i using Fin.cases with
    | zero => exact z0
    | succ j => exact congrFun tz j
  exact ⟨LinearEquiv.ofBijective T ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,lead⟩

private def segreParameterChange (R : Vec k 2 ≃ₗ[k] Vec k 2) (C₀ : Vec k 3 ≃ₗ[k] Vec k 3) :
    Matrix (Fin 2) (Fin 3) k ≃ₗ[k] Matrix (Fin 2) (Fin 3) k :=
  let τ := transposeLinearEquiv (Fin 2) (Fin 3) k k
  ((LinearEquiv.piCongrRight fun _ : Fin 2 ↦ C₀).trans τ).trans
    ((LinearEquiv.piCongrRight fun _ : Fin 3 ↦ R).trans τ.symm)

private theorem segreParameterChange_rankOne (R : Vec k 2 ≃ₗ[k] Vec k 2) (C₀ : Vec k 3 ≃ₗ[k] Vec k 3)
    (u : Vec k 2) (v : Vec k 3) : segreParameterChange R C₀ (vecMulVec u v)=vecMulVec (R u) (C₀ v) := by
  ext i j
  change R (fun h ↦ C₀ ((vecMulVec u v) h) j) i=R u i*C₀ v j
  have each (h : Fin 2) : C₀ ((vecMulVec u v) h)=u h • C₀ v := C₀.map_smul (u h) v
  have col : (fun h ↦ C₀ ((vecMulVec u v) h) j)=C₀ v j • u := funext fun h ↦ by
    rw [each]; exact mul_comm ..
  rw [col,map_smul]
  exact mul_comm ..

/-- The row and column factors of a geometric Segre hyperplane can
both be chosen as first coordinates, with the scalar fixed. The
identity for L holds on all matrices, including those of rank two. -/
theorem segreThreefold_leadingCoordinates {W : Set (Vec k 6)} (E : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k)
    (model : ∀ x,x∈W ↔ ∃ (s t : k) (v : Vec k 3),E x 0=s • v ∧ E x 1=t • v)
    {L : Poly k 6} (lin : L.IsHomogeneous 1) (α : Dual k (Vec k 2)) (β : Dual k (Vec k 3))
    (nα : α≠0) (nβ : β≠0) (factor : ∀ u v,eval (E.symm (vecMulVec u v)) L=α u*β v) :
    ∃ M : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k,
      (∀ x,x∈W ↔ ∃ (u : Vec k 2) (v : Vec k 3),M x=vecMulVec u v) ∧ ∀ x,eval x L=M x 0 0 := by
  obtain ⟨R,first⟩ := segreFirstCoordinate α nα
  obtain ⟨T,second⟩ := segreFirstCoordinate β nβ
  let H := segreParameterChange R T
  let M := E.trans H.symm
  have rankOne (u v) : M.symm (vecMulVec u v)=E.symm (vecMulVec (R u) (T v)) :=
    congrArg E.symm (segreParameterChange_rankOne R T u v)
  have hit (x : Vec k 6) : x∈W ↔ ∃ u v,E x=vecMulVec u v := by
    rw [model]
    constructor
    · rintro ⟨s,t,v,h0,h1⟩
      exact ⟨![s,t],v,funext fun i ↦ by fin_cases i; exact h0; exact h1⟩
    · rintro ⟨u,v,eq⟩
      exact ⟨u 0,u 1,v,by rw [eq]; rfl,by rw [eq]; rfl⟩
  refine ⟨M,fun x ↦ ?_,fun x ↦ ?_⟩
  · rw [hit]
    constructor
    · rintro ⟨u,v,eq⟩
      obtain ⟨u',rfl⟩ := R.surjective u
      obtain ⟨v',rfl⟩ := T.surjective v
      exact ⟨u',v',M.symm.injective (by rw [M.symm_apply_apply,rankOne,←eq,E.symm_apply_apply])⟩
    · rintro ⟨u,v,eq⟩
      exact ⟨R u,T v,E.symm.injective (by rw [E.symm_apply_apply,←rankOne,←eq,M.symm_apply_apply])⟩
  · let f := linearFormEvaluation lin
    have atOne (u : Vec k 2) (v : Vec k 3) : f (M.symm (vecMulVec u v))=u 0*v 0 := by
      change eval (M.symm (vecMulVec u v)) L=_
      rw [rankOne,factor,first,second]
    let D := M x
    have split : vecMulVec ![1,0] (D 0)+vecMulVec ![0,1] (D 1)=D := by
      ext i j; fin_cases i <;> simp [vecMulVec]
    change f x=_
    rw [←M.symm_apply_apply x,show M x=D from rfl,←split,map_add,map_add,atOne,atOne]
    simp [D,vecMulVec]

end DimensionGrowth
