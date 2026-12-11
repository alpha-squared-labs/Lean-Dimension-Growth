/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantTwoSidedAnnihilator

/-! The trace equation on the locus of a one-sided zero product.
When the trace normal has larger rank than the frequency, it is
independent of the zero-product equations. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def matrixLeftAnnihilator (A : Mat k n) : Submodule k (Mat k n) where
  carrier := {X | A*X=0}
  zero_mem' := mul_zero _
  add_mem' := by intro X Y hx hy; exact (mul_add ..).trans (by rw [hx,hy,add_zero])
  smul_mem' := by intro s X hx; exact (Matrix.mul_smul ..).trans (by rw [hx,smul_zero])

def matrixTraceFunctional (N : Mat k n) : Mat k n →ₗ[k] k where
  toFun X := (N*X).trace
  map_add' A B := by rw [mul_add,trace_add]
  map_smul' s A := by rw [Matrix.mul_smul,trace_smul]; rfl

theorem matrixLeftAnnihilator_finrank (A : Mat k n) :
    finrank k (matrixLeftAnnihilator A)=n*(n-A.rank) := by
  let f := A.mulVecLin
  let J : (Fin n → f.ker) →ₗ[k] Mat k n := {
    toFun := fun g i j ↦ (g j).val i
    map_add' := by intro _ _; rfl
    map_smul' := by intro _ _; rfl }
  have injective : Function.Injective J := by
    intro u v eq
    funext j
    exact Subtype.ext (funext fun i ↦ congrFun (congrFun eq i) j)
  have range : J.range=matrixLeftAnnihilator A := by
    ext M
    constructor
    · rintro ⟨g,rfl⟩
      change A*J g=0
      ext i j
      exact congrFun (g j).property i
    · intro member
      change A*M=0 at member
      have kernel (j : Fin n) : M.col j∈f.ker := funext fun i ↦ congrFun (congrFun member i) j
      exact ⟨fun j ↦ ⟨M.col j,kernel j⟩,rfl⟩
  have dim := LinearMap.finrank_range_of_inj injective
  rw [range,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at dim
  have kr := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at kr
  have kernel : finrank k f.ker=n-A.rank := by change finrank k A.mulVecLin.ker=_; omega
  exact dim.trans (congrArg (n*·) kernel)

/-- On matrices with AX=0 the trace functional of N is nonzero if
rank A < rank N. Testing pure tensors with column in ker A detects
every entry of the restriction of N to ker A. -/
theorem matrixLeftAnnihilator_traceIndependent (A N : Mat k n) (higher : A.rank<N.rank) :
    (matrixTraceFunctional N).comp (matrixLeftAnnihilator A).subtype≠0 := by
  intro vanishes
  have kernels : A.mulVecLin.ker≤N.mulVecLin.ker := by
    intro u ker
    change A *ᵥ u=0 at ker
    change N *ᵥ u=0
    funext j
    let H := vecMulVec u (Pi.single j 1)
    have member : H∈matrixLeftAnnihilator A := by
      change A*vecMulVec _ _=0
      rw [mul_vecMulVec,ker,zero_vecMulVec]
    have evaluation := DFunLike.congr_fun vanishes (⟨H,member⟩ : matrixLeftAnnihilator A)
    change (N*vecMulVec u (Pi.single j 1)).trace=0 at evaluation
    simpa only [mul_vecMulVec,trace_vecMulVec,dotProduct_single,mul_one,Pi.zero_apply] using evaluation
  have dimA := A.mulVecLin.finrank_range_add_finrank_ker
  have dimN := N.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dimA dimN
  have le := Submodule.finrank_mono kernels
  omega

theorem matrixLeftAnnihilator_traceDimension (A N : Mat k n) (higher : A.rank<N.rank) :
    finrank k (matrixLeftAnnihilator A ⊓ (matrixTraceFunctional N).ker : Submodule k (Mat k n))+1=n*(n-A.rank) := by
  let W := matrixLeftAnnihilator A
  let f := (matrixTraceFunctional N).comp W.subtype
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero (matrixLeftAnnihilator_traceIndependent A N higher)
  have range : f.ker.map W.subtype=W ⊓ (matrixTraceFunctional N).ker := by
    ext M
    exact ⟨fun ⟨x,fx,e⟩ ↦ e ▸ ⟨x.property,fx⟩,fun ⟨w,x⟩ ↦ ⟨⟨M,w⟩,x,rfl⟩⟩
  have same := (Submodule.equivMapOfInjective W.subtype W.subtype_injective f.ker).finrank_eq
  rw [range] at same
  exact (congrArg (·+1) same.symm).trans (dim.trans (matrixLeftAnnihilator_finrank A))

def matrixRightAnnihilator (A : Mat k n) : Submodule k (Mat k n) :=
  (matrixLeftAnnihilator Aᵀ).comap (transposeLinearEquiv (Fin n) (Fin n) k k).toLinearMap

theorem mem_matrixLeftAnnihilator (X A : Mat k n) : X∈matrixLeftAnnihilator A ↔ A*X=0 := Iff.rfl

theorem mem_matrixRightAnnihilator (X A : Mat k n) : X∈matrixRightAnnihilator A ↔ X*A=0 := by
  change Aᵀ*Xᵀ=0 ↔ X*A=0
  rw [←transpose_mul]
  exact ⟨fun z ↦ by simpa using congrArg Matrix.transpose z,fun z ↦ by simp [z]⟩

theorem matrixRightAnnihilator_traceDimension (A N : Mat k n) (higher : A.rank<N.rank) :
    finrank k (matrixRightAnnihilator A ⊓ (matrixTraceFunctional N).ker : Submodule k (Mat k n))+1=n*(n-A.rank) := by
  let τ := transposeLinearEquiv (Fin n) (Fin n) k k
  have trans : (matrixLeftAnnihilator Aᵀ ⊓ (matrixTraceFunctional Nᵀ).ker).comap τ.toLinearMap=
      matrixRightAnnihilator A ⊓ (matrixTraceFunctional N).ker := by
    ext M
    change (_ ∧ (Nᵀ*Mᵀ).trace=0) ↔ (_ ∧ (N*M).trace=0)
    rw [←transpose_mul,trace_transpose,trace_mul_comm M N]
    rfl
  rw [←trans,Submodule.comap_equiv_eq_map_symm,LinearEquiv.finrank_map_eq]
  simpa only [rank_transpose] using matrixLeftAnnihilator_traceDimension Aᵀ Nᵀ (by simpa only [rank_transpose] using higher)

/-- At every fixed rank-one frequency, a one-sided zero product in
either order leaves at most five original displacement coordinates. -/
theorem determinantCoset_oneSidedFibre (U : Vec k 8 →ₗ[k] Mat k 3) (inj : Function.Injective U)
    (A N : Mat k 3) (one : A.rank=1) (high : 2≤N.rank) (orth : ∀ h, (N*U h).trace=0) :
    finrank k ((matrixLeftAnnihilator A).comap U)≤5 ∧ finrank k ((matrixRightAnnihilator A).comap U)≤5 := by
  have bound (W : Submodule k (Mat k 3)) (dim : finrank k (W ⊓ (matrixTraceFunctional N).ker : Submodule k (Mat k 3))+1=6) :
      finrank k (W.comap U)≤5 := by
    have sub : (W.comap U).map U≤W ⊓ (matrixTraceFunctional N).ker := by
      rintro _ ⟨h,wh,rfl⟩
      exact ⟨wh,orth h⟩
    have reduced := (Submodule.equivMapOfInjective U inj (W.comap U)).finrank_eq.le.trans (Submodule.finrank_mono sub)
    omega
  have higher : A.rank<N.rank := by omega
  exact ⟨bound _ (by simpa only [one] using matrixLeftAnnihilator_traceDimension A N higher),
    bound _ (by simpa only [one] using matrixRightAnnihilator_traceDimension A N higher)⟩

end DimensionGrowth
