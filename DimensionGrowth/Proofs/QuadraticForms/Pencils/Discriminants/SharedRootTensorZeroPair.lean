/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootCubicSection
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootSingularPair
import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootSecondFlag

/-! The vanishing intermediate plane in a common-root tensor splits the
section singular locus into two hyperplanes of the same dimension. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem sharedRootTensor_zero_pair {k : Type} [Field k] [Infinite k] [NeZero (2:k)] {n r : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) {A E S T H : Submodule k (Vec k n)}
    (flag : normalFlag F A S H r) (tensor : sharedRootTensorFlag F E S T H)
    (van : ∀ x∈T,eval x F=0) :
    ∃ S' : Submodule k (Vec k n),S≠S' ∧ finrank k S'=finrank k S ∧ S ⊔ S'=T ∧
      (S : Set (Vec k n)) ∪ (S' : Set _)={x | x∈H ∧ ∀ d∈H,eval x (polar F d)=0} := by
  obtain ⟨_,sh,th,_,N,u,sur,out,kS,kT,_,pair⟩ := tensor
  obtain ⟨L,ext⟩ := N.exists_extend
  have same (x : H) : L x.val=N x := DFunLike.congr_fun ext x
  let w := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 1).comp L
  let z := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 0).comp L
  have kt : H ⊓ w.ker=T := by
    apply le_antisymm
    · intro x hx
      exact (kT ⟨x,hx.1⟩).mp ((congrFun (same ⟨x,hx.1⟩).symm 1).trans hx.2)
    · intro x hx
      exact ⟨th hx,(congrFun (same ⟨x,th hx⟩) 1).trans ((kT _).mpr hx)⟩
  have ks : T ⊓ z.ker=S := kt ▸ binaryCoordinatePlane_kernel H S sh L (fun x ↦ same x ▸ kS x)
  obtain ⟨p,pc⟩ := sur ![0,1]
  obtain ⟨t,tc⟩ := sur ![1,0]
  obtain ⟨a,ac⟩ := out ![1,0]
  obtain ⟨b,bc⟩ := out ![0,1]
  let U := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 0).comp u
  let V := (2:k)⁻¹ • (LinearMap.proj (R:=k) (φ:=fun _ : Fin 2 ↦ k) 1).comp u
  have form (s : S) (x : Vec k n) (hx : x∈H) : eval x (polar F s.val)=U s*z x*w x+V s*(w x)^2 := by
    let v : H := ⟨x,hx⟩
    have diag : x ⬝ᵥ hessian F s.val *ᵥ x=2*eval x (polar F s.val) := by
      rw [←cubicHessianMap_apply hom]
      exact (quadricHessian_spec (cubicPolar_homogeneous hom s.val)).2.2 _
    have h := diag.symm.trans (pair s v v)
    change _=u s 0*L x 0*L x 1+((2:k)⁻¹*u s 1)*(L x 1)^2
    rw [same v]
    simp [binarySymmetricEntries,sharedRootMatrix,mulVec,dotProduct,Fin.sum_univ_two] at h
    field_simp [NeZero.ne (2:k)]
    linear_combination h
  have nu : V b≠0 := mul_ne_zero (inv_ne_zero (NeZero.ne (2:k))) ((congrFun bc 1).trans_ne one_ne_zero)
  obtain ⟨m,_,_,ne,dim,total,intrinsic⟩ := sharedRoot_singularPair_of_odd hom flag w z kt ks p.val t.val
    p.property (congrFun ((same p).trans pc) 1) ((kT t).mp (congrFun tc 1)) (congrFun ((same t).trans tc) 0)
    U V ⟨b,congrFun bc 0,nu⟩ ⟨a,(congrFun ac 0).trans_ne one_ne_zero⟩ form van
  exact ⟨_,ne,dim,total,intrinsic⟩

end DimensionGrowth
