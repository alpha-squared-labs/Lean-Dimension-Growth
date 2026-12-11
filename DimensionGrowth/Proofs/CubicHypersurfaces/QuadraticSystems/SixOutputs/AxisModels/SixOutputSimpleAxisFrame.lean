/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSimpleAxisDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputMixedAxisCoefficients
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwoScalarSum
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Exact ground-field frames when the residual has a simple root at the
marked base direction. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.SixOutputMixedFrame
variable {k : Type} [Field k]

private theorem simpleCoefficients [NeZero (2:k)] [NeZero (3:k)]
    (H : NormalForms k 4 6) (shape : sixOutputSimpleAxisSystem H.geometricModel)
    (S : Vec k 4 ≃ₗ[k] Vec k 4) (L : Vec k 6 ≃ₗ[k] Vec k 6) (J : Vec k 4 →ₗ[k] Vec k 6)
    (c : Vec k 5) (out : ∀ x,H.mapValue (S x)=L (values x))
    (res : ∀ x,eval (S x) H.residual=dot (J x) (values x)+dot c (remainder x))
    (coeff : c 1=eval (S (axis k)) H.residual)
    (ray : ∀ p : Vec (Alg k) 4,(jacobian H.geometricModel.outputs p).rank≤1 →
      p∈(Alg k) ∙ extendVec (algebraMap k (Alg k)) (S (axis k))) : c 1=0 ∧ c 2≠0 := by
  let φ := algebraMap k (Alg k)
  let a := S (axis k)
  let v := extendVec φ a
  obtain ⟨line,_,_,p,np,_,rank,zp,w,hw,nw⟩ := shape
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (ray p rank.le)
  have ns : s≠0 := fun h ↦ np (by simpa only [h,zero_smul] using hs.symm)
  rw [←hs,H.geometricModel.cubic.eval_smul] at zp
  have van : eval v (geometric H.residual)=0 := (mul_eq_zero.mp zp).resolve_left (pow_ne_zero _ ns)
  have zc : c 1=0 := coeff.trans ((map_eq_zero φ).mp ((MvPolynomial.map_eval φ a H.residual).trans van))
  refine ⟨zc,?_⟩
  intro dead
  let b := S.toLinearMap.comp (baseLineCoordinates k)
  let W := b.range
  have inj : Function.Injective b := by
    intro x y h
    have both : baseLineCoordinates k x=baseLineCoordinates k y := S.injective h
    funext i;fin_cases i
    · exact congrFun both 2
    · exact congrFun both 3
  have rk : finrank k W=2 := (LinearEquiv.ofInjective b inj).finrank_eq.symm.trans (finrank_fin_fun ..)
  have zero (u) : H.mapValue (b u)=0 := by
    change H.mapValue (S (baseLineCoordinates k u))=0
    rw [out,show values (baseLineCoordinates k u)=0 by funext i;fin_cases i <;> simp [values,baseLineCoordinates],map_zero]
  obtain ⟨V,dim,fibre⟩ := normalForms_singleLine_zeroFiber H.geometricModel line
  have inc : baseSpace W≤V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    change extendVec φ (b u)∈(V : Set _)
    rw [←fibre]
    apply funext
    intro i
    exact (MvPolynomial.map_eval φ (b u) (H.outputs i)).symm.trans ((congrArg φ (congrFun (zero u) i)).trans φ.map_zero)
  have eq : baseSpace W=V := Submodule.eq_of_le_of_finrank_eq inc ((baseSpace_finrank W).trans (rk.trans dim.symm))
  let D := dotProductEquiv (Alg k) (Fin 4) (gradientAt H.geometricModel.residual v)
  have grad : gradientAt H.geometricModel.residual v=extendVec φ (gradientAt H.residual a) := by
    funext i
    change eval v (pderiv i (geometric H.residual))=φ (eval a (pderiv i H.residual))
    rw [show pderiv i (geometric H.residual)=geometric (pderiv i H.residual) from pderiv_map ..]
    exact (MvPolynomial.map_eval ..).symm
  have annihilates : baseSpace W≤D.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    change gradientAt H.geometricModel.residual v ⬝ᵥ extendVec φ (b u)=0
    rw [dotProduct_comm,grad]
    have h : b u ⬝ᵥ gradientAt H.residual a=0 := by
      simpa [a,b,zc,dead,baseLineCoordinates] using axisPolar H S J c res (baseLineCoordinates k u) rfl
    exact (φ.map_dotProduct _ _).symm.trans ((congrArg φ h).trans φ.map_zero)
  have member : w∈baseSpace W := by
    rw [eq]
    change w∈(V : Set _)
    rw [←fibre];exact hw
  have flat : gradientAt H.geometricModel.residual v ⬝ᵥ w=0 := annihilates member
  apply nw
  rw [←hs,cubicGradient_smul H.geometricModel.cubic,dotProduct_smul]
  change s^2 • (w ⬝ᵥ gradientAt H.geometricModel.residual v)=0
  rw [dotProduct_comm,flat,smul_zero]

private theorem changeAndShear_normal (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
    (S : Vec k 4 ≃ₗ[k] Vec k 4) (L : Vec k 6 ≃ₗ[k] Vec k 6) (J : Vec k 4 →ₗ[k] Vec k 6)
    (R : Vec k 4 → k) (form : ∀ a x,eval (e.symm (a,S x)) F=
      dot a (L (values x))+dot (J x) (values x)+R x) :
    ∃ E : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4),
      (∀ y, S (E y).2 = (e y).2) ∧ ∀ a x,eval (E.symm (a,x)) F=dot a (values x)+R x := by
  let D := rankTwoDualFrame L
  let p := LinearMap.snd k (Vec k 6) (Vec k 4)
  let U := (D.toLinearMap.comp (LinearMap.fst k (Vec k 6) (Vec k 4)-J.comp p)).prod (S.toLinearMap.comp p)
  have onto : Function.Surjective U := by
    rintro ⟨a,x⟩
    refine ⟨(D.symm a+J (S.symm x),S.symm x),?_⟩
    change (D (D.symm a+J (S.symm x)-J (S.symm x)),S (S.symm x))=(a,x)
    simp
  let B := LinearEquiv.ofBijective U ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr onto,onto⟩
  refine ⟨e.trans B.symm,fun y ↦ congrArg Prod.snd (B.apply_symm_apply (e y)),fun a x ↦ ?_⟩
  change eval (e.symm (D (a-J x),S x)) F=_
  rw [form,rankTwoDualFrame_pair]
  change (a-J x) ⬝ᵥ values x+J x ⬝ᵥ values x+R x=a ⬝ᵥ values x+R x
  rw [sub_dotProduct,sub_add_cancel]

private theorem changeAndShear (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
    (S : Vec k 4 ≃ₗ[k] Vec k 4) (L : Vec k 6 ≃ₗ[k] Vec k 6) (J : Vec k 4 →ₗ[k] Vec k 6)
    (R : Vec k 4 → k) (form : ∀ a x,eval (e.symm (a,S x)) F=
      dot a (L (values x))+dot (J x) (values x)+R x) :
    ∃ E : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4),∀ a x,eval (E.symm (a,x)) F=dot a (values x)+R x := by
  obtain ⟨E,_,read⟩ := changeAndShear_normal F e S L J R form
  exact ⟨E,read⟩

private def normalShift (q : k) : Vec k 4 ≃ₗ[k] Vec k 4 where
  toFun x := ![x 0,x 1,x 2,x 3+q*x 0]
  invFun x := ![x 0,x 1,x 2,x 3-q*x 0]
  left_inv x := by funext i;fin_cases i <;> simp
  right_inv x := by funext i;fin_cases i <;> simp
  map_add' x y := by funext i;fin_cases i <;> simp;ring
  map_smul' r x := by funext i;fin_cases i <;> simp;ring

private def outputShift (q : k) : Vec k 6 ≃ₗ[k] Vec k 6 where
  toFun v := ![v 0,v 1,v 2,v 3+q*v 0,v 4,v 5+q*v 1]
  invFun v := ![v 0,v 1,v 2,v 3-q*v 0,v 4,v 5-q*v 1]
  left_inv v := by funext i;fin_cases i <;> simp
  right_inv v := by funext i;fin_cases i <;> simp
  map_add' x y := by funext i;fin_cases i <;> simp <;> ring
  map_smul' r x := by funext i;fin_cases i <;> simp <;> ring

/-- Ground-field elimination of xz² using the nonzero z²w coefficient. -/
theorem removeSimpleMixed_withMask (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
    (c : Vec k 5) (z : c 1=0) (nz : c 2≠0)
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (values x)+dot c (remainder x)) :
    ∃ E : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4),
      {y | values (E y).2 ≠ 0} = {y | values (e y).2 ≠ 0} ∧ ∀ a x,eval (E.symm (a,x)) F=
      dot a (values x)+(c 2*x 2^2*x 3+c 3*x 2*x 3^2+c 4*x 3^3) := by
  let q := -(c 0/c 2)
  let X (i : Fin 4) := (LinearMap.proj i : Vec k 4 →ₗ[k] k)
  let J : Vec k 4 →ₗ[k] Vec k 6 := LinearMap.pi
    ![(c 3*q^2) • X 2+(3*c 4*q^2) • X 3+(c 4*q^3) • X 0,0,0,
      (2*c 3*q) • X 2+(3*c 4*q) • X 3,0,0]
  have cancel : c 0+c 2*q=0 := by dsimp only [q];field_simp [nz];ring
  have vals (x : Vec k 4) : values (normalShift q x)=outputShift q (values x) := by
    funext i;fin_cases i <;> simp [values,normalShift,outputShift] <;> ring
  obtain ⟨E,normal,binary⟩ := changeAndShear_normal F e (normalShift q) (outputShift q) J
    (fun x ↦ c 2*x 2^2*x 3+c 3*x 2*x 3^2+c 4*x 3^3) (by
      intro a x
      rw [form,vals]
      suffices h : dot c (remainder (normalShift q x))=dot (J x) (values x)+
          (c 2*x 2^2*x 3+c 3*x 2*x 3^2+c 4*x 3^3) by rw [h];abel
      simp [normalShift,remainder,J,X,values,dot,Fin.sum_univ_succ,z]
      linear_combination x 0*x 2^2*cancel)
  refine ⟨E,?_,binary⟩
  ext y
  change values (E y).2 ≠ 0 ↔ values (e y).2 ≠ 0
  rw [←normal y,vals,(outputShift q).map_ne_zero_iff]

theorem removeSimpleMixed (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
    (c : Vec k 5) (z : c 1=0) (nz : c 2≠0)
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (values x)+dot c (remainder x)) :
    ∃ E : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4),∀ a x,eval (E.symm (a,x)) F=
      dot a (values x)+(c 2*x 2^2*x 3+c 3*x 2*x 3^2+c 4*x 3^3) := by
  obtain ⟨E,_,read⟩ := removeSimpleMixed_withMask F e c z nz form
  exact ⟨E,read⟩

end DimensionGrowth.SixOutputMixedFrame

namespace DimensionGrowth
open SixOutputMixedFrame

/-- In a single invertible frame over the counting field the residual is
binary, with a simple root at the marked direction. -/
theorem sixOutput_simpleAxis_polynomialFrame {k : Type} [Field k] [IsGalois k (Alg k)]
    [NeZero (2:k)] [NeZero (3:k)] (grid : Finset k) (size : 2<grid.card)
    {F : Poly k 10} (hom : F.IsHomogeneous 3) (model : geomNormal F 4 6 sixOutputSimpleAxisSystem) :
    ∃ (E : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (b : Vec k 3),b 0≠0 ∧
      ∀ a x,eval (E.symm (a,x)) F=dot a (values x)+(b 0*x 2^2*x 3+b 1*x 2*x 3^2+b 2*x 3^3) := by
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (3:k))⟩
  obtain ⟨e,H,shape,form⟩ := sixOutput_simpleAxis_rationalFrame hom model
  have line := shape.1
  obtain ⟨p,np,hp,rank,_,_⟩ := shape.2.2.2
  obtain ⟨S,L,J,c,out,res,_,_,_,coeff,ray⟩ := groundNormalForm grid size H line ⟨p,np,hp,rank⟩
  obtain ⟨z,nz⟩ := simpleCoefficients H shape S L J c out res coeff ray
  obtain ⟨e',bound⟩ := changeAndShear F e S L J (fun x ↦ dot c (remainder x)) (fun a x ↦ by
    rw [form,out,res,add_assoc])
  obtain ⟨E,frame⟩ := removeSimpleMixed F e' c z nz bound
  exact ⟨E,![c 2,c 3,c 4],nz,frame⟩

end DimensionGrowth
