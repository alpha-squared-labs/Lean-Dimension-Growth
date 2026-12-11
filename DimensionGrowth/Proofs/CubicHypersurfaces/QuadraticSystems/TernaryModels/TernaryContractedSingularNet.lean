/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernarySingularNetPivot
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryContractedSplitFrame
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularTopQuadrics

/-! A wholly singular ternary net with a contracted ground line either
has a common null direction or vanishes on a common ground hyperplane. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem ternaryContracted_singularNet {k : Type} [Field k] [NeZero (2:k)] (V : Submodule k (Poly k 3))
    (qhom : ∀ Q∈V,Q.IsHomogeneous 2) (contracted : ¬noContractedRadicalLine V)
    (sing : ∀ Q∈V,(quadricHessian k 3 Q).det=0) :
    (∃ v : Vec k 3,v≠0 ∧ ∀ Q∈V,quadricHessian k 3 Q *ᵥ v=0) ∨
      ∃ l : Dual k (Vec k 3),l≠0 ∧ ∀ Q∈V,∀ t,l t=0 → eval t Q=0 := by
  obtain ⟨q,T,xy⟩ := ternaryContracted_splitFrame V qhom contracted
  let H := quadricHessian k 3
  let A := T.toLinearMap.toMatrix'
  let J : V →ₗ[k] Mat k 3 := {
    toFun := fun Q ↦ Aᵀ*(H Q.val)*A
    map_add' := fun Q R ↦ by simp only [Submodule.coe_add,map_add,mul_add,add_mul]
    map_smul' := fun c Q ↦ by simp only [Submodule.coe_smul_of_tower,map_smul,mul_smul_comm,smul_mul_assoc];rfl }
  have sy (Q : V) : (J Q).IsSymm := by
    change (Aᵀ*H Q.val*A)ᵀ=Aᵀ*H Q.val*A
    rw [transpose_mul,transpose_mul,transpose_transpose,(quadricHessian_spec (qhom _ Q.property)).1.eq,Matrix.mul_assoc]
  have van (Q : V) : (J Q).det=0 := by change (Aᵀ*H Q.val*A).det=0;rw [det_mul,det_mul,sing _ Q.property,mul_zero,zero_mul]
  have ax (x : Vec k 3) : A*ᵥx=T x := T.toLinearMap.toMatrix'_mulVec x
  have diagonal (Q : V) (x : Vec k 3) : quad (J Q) x=2*eval (T x) Q.val := by
    change x ⬝ᵥ (Aᵀ*H Q.val*A) *ᵥ x=_
    rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm _ (A*ᵥx)]
    rw [ax]
    exact (quadricHessian_spec (qhom _ Q.property)).2.2 (T x)
  let U : Mat k 3 := !![0,1,0;1,0,0;0,0,0]
  have us : U.IsSymm := by ext i j;fin_cases i <;> fin_cases j <;> rfl
  have pivot : J q=U := by
    have eq := SixRegular.symmetricMatrix_of_quad us (sy q) (c:=1) (by
      intro x;rw [diagonal,xy,one_mul]
      simp [U,quad,dot,mulVec,dotProduct,Fin.sum_univ_three];ring)
    simpa using eq
  rcases ternarySingular_splitPivot J sy van q pivot with zero|left|right
  · left
    let v : Vec k 3 := Pi.single 2 1
    have nv : v≠0 := by simp [v]
    refine ⟨T v,T.map_ne_zero_iff.mpr nv,?_⟩
    intro Q vq
    obtain ⟨z0,z1,z2⟩ := zero ⟨Q,vq⟩
    have nil : J ⟨Q,vq⟩ *ᵥ v=0 := by
      funext i;rw [show v=_ from rfl,mulVec_single_one];fin_cases i <;> assumption
    have det : A.det≠0 := Matrix.det_ne_zero_of_left_inverse (A:=A) (B:=T.symm.toLinearMap.toMatrix') (by
      rw [show A=T.toLinearMap.toMatrix' from rfl,←LinearMap.toMatrix'_comp];simp)
    apply Matrix.mulVec_injective_of_det_ne_zero (det_transpose A ▸ det : Aᵀ.det≠0)
    rw [mulVec_zero]
    change (Aᵀ*H Q*A) *ᵥ v=0 at nil
    rw [←mulVec_mulVec,←mulVec_mulVec,ax] at nil
    exact nil
  · right
    let l := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 3 ↦ k) 1).comp T.symm.toLinearMap
    have nl : l≠0 := by intro eq;have hx := DFunLike.congr_fun eq (T (Pi.single 1 1));simp [l] at hx
    refine ⟨l,nl,?_⟩
    intro Q vq t z
    let u := T.symm t
    obtain ⟨a,d,f⟩ := left ⟨Q,vq⟩
    have h := diagonal ⟨Q,vq⟩ u
    have uz : u 1=0 := z
    rw [show T u=t from T.apply_symm_apply _,show quad (J ⟨Q,vq⟩) u=0 by
      simp [quad,dot,mulVec,dotProduct,Fin.sum_univ_three,uz,a,d,f,(sy ⟨Q,vq⟩).apply 0 2]] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (NeZero.ne (2:k))
  · right
    let l := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 3 ↦ k) 0).comp T.symm.toLinearMap
    have nl : l≠0 := by intro eq;have hx := DFunLike.congr_fun eq (T (Pi.single 0 1));simp [l] at hx
    refine ⟨l,nl,?_⟩
    intro Q vq t z
    let u := T.symm t
    obtain ⟨c,e,f⟩ := right ⟨Q,vq⟩
    have h := diagonal ⟨Q,vq⟩ u
    have uz : u 0=0 := z
    rw [show T u=t from T.apply_symm_apply _,show quad (J ⟨Q,vq⟩) u=0 by
      simp [quad,dot,mulVec,dotProduct,Fin.sum_univ_three,uz,c,e,f,(sy ⟨Q,vq⟩).apply 1 2]] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (NeZero.ne (2:k))

end DimensionGrowth
