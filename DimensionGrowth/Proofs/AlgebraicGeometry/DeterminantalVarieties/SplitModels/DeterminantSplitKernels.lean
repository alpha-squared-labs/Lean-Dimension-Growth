/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantKernelFourier
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOneImages
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Isomorphisms

/-! In the split form each fixed kernel-pair sum is either zero or a
single character value times the exact number of free matrices. Its
consistency and Fourier support are stated on the original subspaces. -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

omit [Fintype k] in
theorem determinantSplit_traceAnnihilator (A : Mat k 3) (W : Submodule k (Vec k 3)) :
    (∀ X : Mat k 3,W≤X.mulVecLin.ker → (A*X).trace=0) ↔ A.mulVecLin.range≤W := by
  constructor
  · intro vanish z hz
    obtain ⟨x,rfl⟩ := hz
    rw [←Subspace.dualAnnihilator_dualCoannihilator_eq (W:=W)]
    apply (Submodule.mem_dualCoannihilator _).mpr
    intro φ annihilate
    obtain ⟨y,eq⟩ := (dotProductEquiv k (Fin 3)).surjective φ
    have eval (v : Vec k 3) : y ⬝ᵥ v=φ v := DFunLike.congr_fun eq v
    have inKernel : W≤(vecMulVec x y).mulVecLin.ker := by
      intro v hv
      change vecMulVec x y *ᵥ v=0
      rw [vecMulVec_mulVec,eval,(W.mem_dualAnnihilator φ).mp annihilate _ hv]
      simp
    have trace := vanish _ inKernel
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,eval] at trace
    exact trace
  · intro range X kernel
    have eq : X.mulVecLin.comp A.mulVecLin=0 := LinearMap.range_le_ker_iff.mp (range.trans kernel)
    have zero : X*A=0 := by
      apply_fun LinearMap.toMatrix' at eq
      simpa only [LinearMap.toMatrix'_comp,Matrix.toMatrix'_mulVecLin,LinearEquiv.map_zero] using eq
    rw [trace_mul_comm,zero,trace_zero]

omit [Fintype k] in
theorem determinantSplit_kernelDimension (W : Submodule k (Vec k 3)) :
    finrank k (determinantKernelSpace (ternaryMatrixFrame k).toLinearMap W)=3*(3-finrank k W) := by
  let V := Vec k 3
  let Q := V ⧸ W
  let K := ternaryMatrixFrame k
  let T : (Q →ₗ[k] V) →ₗ[k] Vec k 9 := {
    toFun := fun f ↦ K.symm (LinearMap.toMatrix' (f.comp W.mkQ))
    map_add' := by
      intro f g
      change K.symm (LinearMap.toMatrix' (f.comp W.mkQ+g.comp W.mkQ))=_
      rw [map_add,map_add]
    map_smul' := by
      intro c f
      change K.symm (LinearMap.toMatrix' (c • (f.comp W.mkQ)))=_
      rw [map_smul,map_smul]
      rfl }
  have mat (f : Q →ₗ[k] V) : (K (T f)).mulVecLin=f.comp W.mkQ := by
    change (K (K.symm (LinearMap.toMatrix' (f.comp W.mkQ)))).mulVecLin=_
    rw [K.apply_symm_apply,LinearMap.mulVecLin_toMatrix']
  have inj : Function.Injective T := by
    intro f g eq
    have e : f.comp W.mkQ=g.comp W.mkQ := (mat f).symm.trans
      ((congrArg (fun v ↦ (K v).mulVecLin) eq).trans (mat g))
    apply LinearMap.ext
    intro x
    obtain ⟨u,rfl⟩ := W.mkQ_surjective x
    exact DFunLike.congr_fun e u
  have range : T.range=determinantKernelSpace K.toLinearMap W := by
    ext x
    constructor
    · rintro ⟨f,rfl⟩
      change W≤(K (T f)).mulVecLin.ker
      rw [mat]
      intro v hv
      change f (W.mkQ v)=0
      rw [show W.mkQ v=0 from (Submodule.Quotient.mk_eq_zero W).mpr hv,map_zero]
    · intro mem
      let f := W.liftQ (K x).mulVecLin mem
      refine ⟨f,?_⟩
      apply K.injective
      apply Matrix.mulVecLin_injective
      rw [mat]
      rfl
  have dim := LinearMap.finrank_range_of_inj inj
  rw [range,Module.finrank_linearMap] at dim
  have size := Submodule.finrank_quotient_add_finrank W
  rw [finrank_fin_fun] at size
  calc
    _ = finrank k Q*finrank k V := dim
    _ = _ := by rw [show finrank k Q=3-finrank k W by change finrank k (Vec k 3 ⧸ W)=_; omega,
      show finrank k V=3 from finrank_fin_fun k,mul_comm]

omit [Fintype k] in
/-- A pair of prescribed split kernels is consistent exactly when the
shift kills their intersection. -/
theorem determinantSplit_pairConsistent (H : Mat k 3) (B D : Submodule k (Vec k 3)) :
    (∃ X : Mat k 3,B≤X.mulVecLin.ker ∧ D≤(X+H).mulVecLin.ker) ↔ B⊓D≤H.mulVecLin.ker := by
  constructor
  · rintro ⟨X,inB,inD⟩ u hu
    have first : X *ᵥ u=0 := inB hu.1
    have second : (X+H) *ᵥ u=0 := inD hu.2
    change H *ᵥ u=0
    simpa only [Matrix.add_mulVec,first,zero_add] using second
  · intro meet
    let f : Vec k 3 →ₗ.[k] Vec k 3 := ⟨B,0⟩
    let g : Vec k 3 →ₗ.[k] Vec k 3 := ⟨D,(-H.mulVecLin).comp D.subtype⟩
    have compatible (x : f.domain) (y : g.domain) (eq : (x:Vec k 3)=y) : f x=g y := by
      have killed : H.mulVecLin y=0 := meet (show (y : Vec k 3)∈B⊓D from ⟨eq ▸ x.2,y.2⟩)
      change 0= -H.mulVecLin y
      rw [killed,neg_zero]
    let pair := f.sup g compatible
    obtain ⟨t,extend⟩ := pair.toFun.exists_extend
    have value (u : pair.domain) : t u=pair u := DFunLike.congr_fun extend u
    refine ⟨LinearMap.toMatrix' t,?_,?_⟩
    · intro x hx
      rw [LinearMap.mulVecLin_toMatrix']
      exact (value ⟨x,((f.left_le_sup g compatible).1 hx)⟩).trans
        ((f.left_le_sup g compatible).2 (x:=⟨x,hx⟩) rfl).symm
    · intro x hx
      change (LinearMap.toMatrix' t+H) *ᵥ x=0
      rw [Matrix.add_mulVec,show LinearMap.toMatrix' t *ᵥ x=t x from DFunLike.congr_fun (LinearMap.mulVecLin_toMatrix' t) x]
      have v : t x= -H.mulVecLin x := (value ⟨x,((f.right_le_sup g compatible).1 hx)⟩).trans
        ((f.right_le_sup g compatible).2 (x:=⟨x,hx⟩) rfl).symm
      exact v ▸ neg_add_cancel _


/-- Consistency, frequency support, and value of every split kernel-pair
summand, including the complex phase at compatible shifts. -/
theorem determinantSplit_kernelPairValue (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h l : Vec k 9) (A : Mat k 3) (trace : ∀ x,dot l x=(A*ternaryMatrixFrame k x).trace)
    (B D : Submodule k (Vec k 3)) :
    let K := ternaryMatrixFrame k
    (¬B⊓D≤(K h).mulVecLin.ker → determinantKernelPairFT ψ K.toLinearMap h l B D=0) ∧
      (B⊓D≤(K h).mulVecLin.ker → ∃ x₀ : Vec k 9, B≤(K x₀).mulVecLin.ker ∧ D≤(K (x₀+h)).mulVecLin.ker ∧
        determinantKernelPairFT ψ K.toLinearMap h l B D=ψ (dot l x₀)*
          (if A.mulVecLin.range≤B⊔D then (Fintype.card k : ℂ)^(3*(3-finrank k (B⊔D : Submodule k (Vec k 3)))) else 0)) := by
  intro K
  have compatible : (∃ x : Vec k 9,x∈determinantKernelSpace K.toLinearMap B ∧ x+h∈determinantKernelSpace K.toLinearMap D) ↔
      B⊓D≤(K h).mulVecLin.ker := by
    rw [←determinantSplit_pairConsistent (K h) B D]
    constructor
    · rintro ⟨x,b,d⟩
      refine ⟨K x,b,?_⟩
      change D≤(K (x+h)).mulVecLin.ker at d
      rwa [map_add] at d
    · rintro ⟨X,b,d⟩
      refine ⟨K.symm X,?_,?_⟩
      · change B≤(K (K.symm X)).mulVecLin.ker
        rwa [K.apply_symm_apply]
      · change D≤(K (K.symm X+h)).mulVecLin.ker
        rwa [map_add,K.apply_symm_apply]
  refine ⟨fun inconsistent ↦ determinantKernelPair_empty ψ _ _ _ _ _ (inconsistent ∘ compatible.mp),?_⟩
  intro possible
  obtain ⟨x,b,d⟩ := compatible.mpr possible
  refine ⟨x,b,d,?_⟩
  have on : (∀ y∈determinantKernelSpace K.toLinearMap (B⊔D),dot l y=0) ↔ A.mulVecLin.range≤B⊔D := by
    rw [←determinantSplit_traceAnnihilator]
    constructor
    · intro annihilate X kill
      have mem : K.symm X∈determinantKernelSpace K.toLinearMap (B⊔D) := by
        change B⊔D≤(K (K.symm X)).mulVecLin.ker
        rwa [K.apply_symm_apply]
      simpa only [trace,K,LinearEquiv.apply_symm_apply] using annihilate (K.symm X) mem
    · intro annihilate y mem
      rw [trace]
      exact annihilate (K y) mem
  have val := determinantKernelPair_affine ψ nt K.toLinearMap h l B D x b d
  dsimp only at val
  simpa only [on,K,determinantSplit_kernelDimension] using val

end DimensionGrowth
