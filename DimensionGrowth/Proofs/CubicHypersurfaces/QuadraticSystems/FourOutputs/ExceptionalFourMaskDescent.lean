/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourHessianDet
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugatePlanePair

/-! In the effective quotient of `Claim.exceptionalFourOutputModel` the exceptional endpoint
hyperplane itself descends. Its multiplicity in the Hessian determinant
distinguishes it from the other hyperplane. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.ExceptionalFour

private theorem higherFactor_kernel_le {E : Type} [Field E] [Infinite E] {n : ℕ}
    (x y x' y' : Module.Dual E (Vec E n)) (a b : E) (nb : b≠0)
    (live : ∃ v,x' v≠0) (identity : ∀ z,a*(x z)^2*(y z)^6=b*(x' z)^2*(y' z)^6) :
    y.ker≤y'.ker := by
  intro z hy
  change y z=0 at hy
  change y' z=0
  by_contra ny
  have hz : x' z=0 := by
    have atz := identity z
    rw [hy,zero_pow (by decide : 6≠0),mul_zero] at atz
    exact (pow_eq_zero_iff (by decide : 2≠0)).mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp atz.symm).resolve_right (pow_ne_zero 6 ny))).resolve_left nb)
  obtain ⟨v,nv⟩ := live
  let X := Polynomial.X (R:=E)
  let C := Polynomial.C (R:=E)
  let L := C a*(C (x z)+X*C (x v))^2*X^4*C (y v)^6
  let R := C b*C (x' v)^2*(C (y' z)+X*C (y' v))^6
  have pre : X^2*L=X^2*R := by
    apply Polynomial.funext
    intro t
    have idt := identity (z+t • v)
    simp only [map_add,map_smul,smul_eq_mul,hy,hz,zero_add] at idt
    simp only [L,R,X,C,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
    linear_combination idt
  have equal := mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_ne_zero (R:=E))) pre
  have const := congrArg (Polynomial.eval 0) equal
  simp [L,R,X,C,nb,nv,ny] at const

private def conjugateDual {k : Type} [Field k] {n : ℕ} (σ : Alg k ≃ₐ[k] Alg k)
    (L : Module.Dual (Alg k) (Vec (Alg k) n)) : Module.Dual (Alg k) (Vec (Alg k) n) where
  toFun z := σ.symm (L (extendVec σ.toRingHom z))
  map_add' u v := by
    rw [show extendVec σ.toRingHom (u+v)=extendVec σ.toRingHom u+extendVec σ.toRingHom v from
      funext fun i ↦ σ.map_add (u i) (v i),map_add,map_add]
  map_smul' c u := by
    rw [show extendVec σ.toRingHom (c • u)=σ c • extendVec σ.toRingHom u from funext fun i ↦ σ.map_mul c (u i),map_smul]
    change σ.symm (σ c*L (extendVec σ.toRingHom u))=c*_
    rw [map_mul,σ.symm_apply_apply]

/-- The high multiplicity hyperplane in the given geometric frame of the
original eight-variable cubic is exactly the base change of a rational
hyperplane. This holds for number fields and finite fields of odd characteristic. -/
theorem endpointHyperplane_descends {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:Alg k)]
    (F : Poly k 8) (hom : F.IsHomogeneous 3) (G : Poly (Alg k) 4) (hg : G.IsHomogeneous 3)
    (e : Vec (Alg k) 8 ≃ₗ[Alg k] (Vec (Alg k) 4 × Vec (Alg k) 4))
    (form : ∀ h,eval h (geometric F)=dot (e h).1 (output (e h).2)+eval (e h).2 G) :
    ∃ H : Submodule k (Vec k 8),finrank k H=7 ∧ ∀ z,z∈baseSpace H ↔ (e z).2 1=0 := by
  let E := Alg k
  let row (i : Fin 4) : Module.Dual E (Vec E 8) := (LinearMap.proj i).comp
    ((LinearMap.snd E (Vec E 4) (Vec E 4)).comp e.toLinearMap)
  let Y := (row 1).ker
  have value (i) (v) : row i v=(e v).2 i := rfl
  obtain ⟨a,na,det⟩ := hessianDet_factor (geometric F) (hom.map _) G hg e form
  have invariant (σ : E ≃ₐ[k] E) (x : Vec E 8) :
      σ ((hessian (geometric F) x).det)=(hessian (geometric F) (extendVec σ.toRingHom x)).det := by
    have fixed : MvPolynomial.map σ.toRingHom (geometric F)=geometric F := by
      rw [geometric,MvPolynomial.map_map]
      exact congrArg (fun f : k →+* E ↦ MvPolynomial.map f F) (RingHom.ext σ.commutes)
    have mat : (hessian (geometric F) x).map σ.toRingHom=hessian (geometric F) (extendVec σ.toRingHom x) := by
      ext i j
      have eq := hessianSamples_map σ.toRingHom (geometric F) x i j
      rw [fixed] at eq
      exact eq.symm
    exact (σ.toRingHom.map_det _).trans (congrArg Matrix.det mat)
  have desc : baseSpace (planeFieldPoints k Y)=Y := by
    apply baseSpace_of_galoisStable
    intro σ
    change (geometricPlaneAction 8 σ Y : Set (Vec (Alg k) 8))=(Y : Set (Vec (Alg k) 8))
    apply congrArg SetLike.coe
    apply Submodule.eq_of_le_of_finrank_le _ (geometricPlaneAction_finrank σ Y).ge
    rintro _ ⟨z,hz,rfl⟩
    have comp (i) (q) : conjugateDual σ (row i) q=σ.symm (row i (extendVec σ.toRingHom q)) := rfl
    have eq (q) : a*(row 0 q)^2*(row 1 q)^6=
        σ.symm a*(conjugateDual σ (row 0) q)^2*(conjugateDual σ (row 1) q)^6 := by
      apply σ.injective
      simp only [map_mul,map_pow,comp,σ.apply_symm_apply,value]
      have changeDet := (congrArg σ (det q)).symm.trans ((invariant σ q).trans (det _))
      simpa only [map_mul,map_pow] using changeDet
    let t := e.symm (0,![1,0,0,0])
    have hit : ∃ v,conjugateDual σ (row 0) v≠0 := by
      refine ⟨extendVec σ.symm.toRingHom t,?_⟩
      rw [comp,show extendVec σ.toRingHom (extendVec σ.symm.toRingHom t)=t from funext fun i ↦ σ.apply_symm_apply _,value]
      simp [t]
    have le := higherFactor_kernel_le (row 0) (row 1) _ _ a (σ.symm a) ((map_ne_zero σ.symm).mpr na) hit eq
    exact (map_eq_zero σ.symm).mp (show σ.symm (row 1 (extendVec σ.toRingHom z))=0 from le hz)
  have sur : Function.Surjective (row 1) := fun c ↦ ⟨e.symm (0,![0,c,0,0]),by simp [value]⟩
  have rk := (row 1).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_self,finrank_fin_fun] at rk
  refine ⟨planeFieldPoints k Y,?_,fun z ↦ by rw [desc]; rfl⟩
  rw [←baseSpace_finrank,desc]
  change finrank E (row 1).ker=7
  omega

end DimensionGrowth.ExceptionalFour
