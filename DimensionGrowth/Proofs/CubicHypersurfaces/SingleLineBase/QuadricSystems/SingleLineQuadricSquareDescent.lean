/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareIntrinsicKernel
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricSquareSpace
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois

/-! The unique binary-square three-space and the kernel of its two
normal coordinates descend to the ground field of the effective cubic. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates
variable {k : Type} [Field k] {n : ℕ}
private def act (σ : Alg k ≃ₐ[k] Alg k) {m : ℕ} (x : Vec (Alg k) m) := extendVec σ.toRingHom x
private theorem act_add (σ : Alg k ≃ₐ[k] Alg k) {m : ℕ} (x y : Vec (Alg k) m) :
    act σ (x+y)=act σ x+act σ y := funext fun i ↦ σ.map_add (x i) (y i)
private theorem act_smul (σ : Alg k ≃ₐ[k] Alg k) {m : ℕ} (r : Alg k) (x : Vec (Alg k) m) :
    act σ (r • x)=σ r • act σ x := funext fun i ↦ σ.map_mul r (x i)
private theorem act_inverse (σ : Alg k ≃ₐ[k] Alg k) {m : ℕ} (x : Vec (Alg k) m) :
    act σ (act σ.symm x)=x := funext fun i ↦ σ.apply_symm_apply (x i)

private theorem act_reverse (σ : Alg k ≃ₐ[k] Alg k) {m : ℕ} (x : Vec (Alg k) m) :
    act σ.symm (act σ x)=x := funext fun i ↦ σ.symm_apply_apply (x i)

private theorem conjugateFrame {F : Poly k n} {U : Submodule (Alg k) (Vec (Alg k) n)}
    (M : SquareFrame (geometric F) U) (σ : Alg k ≃ₐ[k] Alg k) :
    ∃ N : SquareFrame (geometric F) (geometricPlaneAction n σ U),
      N.L.ker=geometricPlaneAction n σ M.L.ker := by
  let W := geometricPlaneAction n σ U
  let back (u : W) : U := ⟨act σ.symm u.val,by
    obtain ⟨x,hx,eq⟩ := u.property
    change act σ x=u.val at eq
    rwa [←eq,act_reverse σ]⟩
  let L : Vec (Alg k) n →ₗ[Alg k] Vec (Alg k) 2 := {
    toFun := fun x ↦ act σ (M.L (act σ.symm x))
    map_add' := fun x y ↦ by rw [act_add,map_add,act_add]
    map_smul' := fun r x ↦ by rw [act_smul,map_smul,act_smul,σ.apply_symm_apply];rfl }
  let D : W →ₗ[Alg k] Poly (Alg k) 2 := {
    toFun := fun u ↦ map σ.toRingHom (M.D (back u))
    map_add' := fun x y ↦ by rw [show back (x+y)=back x+back y from Subtype.ext (act_add ..),map_add,map_add]
    map_smul' := fun r x ↦ by
      rw [show back (r • x)=σ.symm r • back x from Subtype.ext (act_smul ..),map_smul,smul_eq_C_mul,map_mul,map_C]
      change C (σ (σ.symm r))*_=r • _
      rw [σ.apply_symm_apply,smul_eq_C_mul] }
  have value (x) : L (act σ x)=act σ (M.L x) := by
    change act σ (M.L (act σ.symm (act σ x)))=_
    rw [act_reverse σ]
  have ker : L.ker=geometricPlaneAction n σ M.L.ker := by
    ext x
    constructor
    · intro hx
      change act σ (M.L (act σ.symm x))=0 at hx
      exact ⟨act σ.symm x,funext fun i ↦ σ.injective ((congrFun hx i).trans σ.map_zero.symm),act_inverse σ x⟩
    · rintro ⟨y,hy,rfl⟩
      change L (act σ y)=0
      rw [value,show M.L y=0 from hy]
      exact funext fun _ ↦ σ.map_zero
  refine ⟨⟨L,D,?_,?_,?_,?_,?_⟩,ker⟩
  · intro y
    obtain ⟨x,hx⟩ := M.onto (act σ.symm y)
    exact ⟨act σ x,by rw [value,hx,act_inverse]⟩
  · rw [ker]
    exact (geometricPlaneAction n σ).monotone M.ker
  · intro u v eq
    have h : M.D (back u)=M.D (back v) := (MvPolynomial.map_injective σ.toRingHom σ.injective) eq
    have same : act σ.symm u.val=act σ.symm v.val := congrArg Subtype.val (M.inj h)
    exact Subtype.ext ((act_inverse σ u.val).symm.trans ((congrArg (fun x ↦ act σ x) same).trans (act_inverse σ v.val)))
  · intro u
    exact (M.quad _).map σ.toRingHom
  intro x u
  let y := act σ.symm x
  have xeq : act σ y=x := act_inverse σ x
  have ueq : act σ (back u).val=u.val := act_inverse σ u.val
  have pol (z : Vec (Alg k) n) : eval (act σ z) (geometric F)=σ (eval z (geometric F)) := geometricAut_eval σ F z
  rw [←show act σ (y+(back u).val)=x+u.val by rw [act_add,xeq,ueq],pol,M.trans,map_add,←pol,xeq]
  change _+σ (eval (M.L y) (M.D (back u)))=_+eval (act σ (M.L y)) (map σ.toRingHom (M.D (back u)))
  exact congrArg (eval x (geometric F)+·) (MvPolynomial.map_eval σ.toRingHom (M.L y) (M.D (back u)))

/-- Both distinguished subspaces descend over the actual ground field. -/
theorem squareFrame_descends [CharZero k] {F : Poly k n} {U : Submodule (Alg k) (Vec (Alg k) n)}
    (M : SquareFrame (geometric F) U) (hom : F.IsHomogeneous 3) (eff : effective F=n)
    (sing : affineDim (singularCone (geometric F))≤4) (three : finrank (Alg k) U=3) :
    baseSpace (planeFieldPoints k U)=U ∧ baseSpace (planeFieldPoints k M.L.ker)=M.L.ker := by
  have stable (σ : Alg k ≃ₐ[k] Alg k) :
      U=geometricPlaneAction n σ U ∧ M.L.ker=geometricPlaneAction n σ M.L.ker := by
    obtain ⟨N,ker⟩ := conjugateFrame M σ
    have uniqueness := M.unique_of_small_singular N (hom.map _) (by rwa [geometric,effective_baseChange]) sing three
      ((geometricPlaneAction_finrank σ U).trans three)
    exact ⟨uniqueness.2,uniqueness.1.trans ker⟩
  exact ⟨baseSpace_of_galoisStable U (fun σ ↦ congrArg SetLike.coe (stable σ).1.symm),
    baseSpace_of_galoisStable M.L.ker (fun σ ↦ congrArg SetLike.coe (stable σ).2.symm)⟩

end DimensionGrowth.BinaryOutputCoordinates
