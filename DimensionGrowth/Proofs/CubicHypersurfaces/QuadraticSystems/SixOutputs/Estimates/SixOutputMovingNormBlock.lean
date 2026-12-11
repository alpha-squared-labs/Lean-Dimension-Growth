/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPresentation
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPresentation
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineUnramifiedBaseDescent
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.GeometricSixPlanePair
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryActivity
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! In the genuinely moving six-output case the two geometric free
planes give an anisotropic binary quadratic block over the ground field. -/
public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

/-- If the gradient of a cubic vanishes on two distinct hyperplanes
in their span, it vanishes on a third direction only if it vanishes on
the entire span. The two hyperplanes can be given over any odd field. -/
private theorem gradient_twoHyperplanes {k : Type} [Field k] [NeZero (2:k)] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (U V : Submodule k (Vec k n))
    (du : finrank k U=finrank k (U⊓V : Submodule k _)+1)
    (dv : finrank k V=finrank k (U⊓V : Submodule k _)+1)
    (quietU : ∀ x∈U,gradientAt F x=0) (quietV : ∀ x∈V,gradientAt F x=0)
    (proper : ∃ x∈U⊔V,gradientAt F x≠0) (x : Vec k n) (hx : x∈U⊔V) :
    gradientAt F x=0 ↔ x∈U ∨ x∈V := by
  refine ⟨?_,fun h ↦ h.elim (quietU x) (quietV x)⟩
  intro zero
  by_contra! off
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  let I := U⊓V
  have nu : u∉I := fun h ↦ off.2 (V.add_mem h.2 hv)
  have nv : v∉I := fun h ↦ off.1 (U.add_mem hu h.1)
  have generate (P : Submodule k (Vec k n)) (iP : I≤P) (dP : finrank k P=finrank k I+1)
      (t : Vec k n) (mem : t∈P) (outside : t∉I) : I⊔(k ∙ t)=P := by
    have ht : t∈I⊔(k ∙ t) := (show k ∙ t≤I⊔(k ∙ t) from le_sup_right) (Submodule.mem_span_singleton_self t)
    have strict : I<I⊔(k ∙ t) := lt_of_le_of_ne le_sup_left (fun e ↦ outside (e.symm ▸ ht))
    exact Submodule.eq_of_le_of_finrank_le (sup_le iP ((Submodule.span_singleton_le_iff_mem ..).mpr mem))
      (dP ▸ Submodule.finrank_lt_finrank_of_lt strict)
  have genU := generate U inf_le_left du u hu nu
  have genV := generate V inf_le_right dv v hv nv
  have mixed : hessian F u *ᵥ v=0 := by
    simpa only [cubicGradient_add hom,quietU u hu,quietV v hv,zero_add,add_zero] using zero
  obtain ⟨y,hy,ny⟩ := proper
  apply ny
  obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨i,hi,_,ha,rfl⟩ := Submodule.mem_sup.mp (genU.symm ▸ hs)
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨j,hj,_,hb,rfl⟩ := Submodule.mem_sup.mp (genV.symm ▸ ht)
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hb
  have hs' : a • u∈U := U.smul_mem a hu
  have ht' : b • v∈V := V.smul_mem b hv
  rw [show (i+a • u)+(j+b • v)=i+j+(a • u+b • v) by abel,
    cubicGradient_twoPlaneCore hom U V quietU quietV _ (Submodule.add_mem_sup hs' ht') _ (I.add_mem hi hj),
    cubicGradient_add hom,quietU _ hs',quietV _ ht',zero_add,add_zero,
    ←cubicHessianMap_apply hom,map_smul,cubicHessianMap_apply hom,smul_mulVec,mulVec_smul,mixed,smul_zero,smul_zero]

/-- All ground-field points of the seven-dimensional hull at which the
gradient vanishes lie in the five-dimensional intersection. Every
nonzero vector in the complementary binary block has nonzero quadratic
value. The matrix and the ten gradient coefficients are over k. -/
theorem sixOutput_movingAnisotropicPencil {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:Alg k)]
    (E : Endpoint k 10 6 4) (li : LinearIndependent (Alg k) E.H)
    (gen : (endpointNormalForms E li).genericallyFinite)
    (moving : ∃ τ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction 10 τ (geometricEndpointFreePlane E)≠geometricEndpointFreePlane E) :
    ∃ (I D W : Submodule k (Vec k 10)) (b : Basis (Fin 2) k W) (A : Mat k 2) (c : Vec k 10),
      finrank k I=5 ∧ finrank k D=7 ∧ Disjoint I W ∧ I⊔W=D ∧
      (∀ x∈D,eval x E.F=0) ∧ (∀ x∈D,gradientAt E.F x=0 ↔ x∈I) ∧ A.IsSymm ∧ IsUnit A ∧ c≠0 ∧
      (∀ w,quad A w=0 ↔ w=0) ∧
      ∀ (i : Fin 10) (w : Vec k 2),eval (frameEmbedding b w) (pderiv i E.F)=c i*quad A w := by
  let K := Alg k
  let φ := algebraMap k K
  let U := geometricEndpointFreePlane E
  obtain ⟨σ,I,D,π,u,H,dif,core,hull,ri,rd,onto,ker,span,pol,_,_⟩ := sixQuaternary_movingPolars E li gen moving
  let V := geometricPlaneAction 10 σ U
  have ru : finrank K U=6 := endpointFramePlane_finrank E.frame
  have rv : finrank K V=6 := (geometricPlaneAction_finrank σ U).trans ru
  have rI : finrank K (U⊓V : Submodule K _)=5 := core ▸ (baseSpace_finrank I).trans ri
  have sU : (U:Set _)⊆singularCone (geometric E.F) := fun x hx ↦
    (endpointNormalForms E li).singular_of_normalZero E.frame.toLinearMap E.eqn x hx
  have sV : (V:Set _)⊆singularCone (geometric E.F) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨van,all⟩ := sU hx
    refine ⟨(geometricAut_eval σ E.F x).trans ((congrArg σ van).trans σ.map_zero),fun i ↦ ?_⟩
    have der : pderiv i (geometric E.F)=geometric (pderiv i E.F) := pderiv_map ..
    change eval (extendVec σ.toRingHom x) (pderiv i (geometric E.F))=0
    rw [der,geometricAut_eval,←der,all,map_zero]
  have flat := (endpointSumOfFreePlanes E U V (geometricEndpointFreePlane_laws E)
    (endpointPlaneLaws_conjugate E U (geometricEndpointFreePlane_laws E) σ) (NeZero.ne _)).1
  let M := endpointNormalForms E li
  have present : M.hasModel (geometric E.F) := ⟨E.frame.toLinearMap,E.frame.surjective,E.eqn⟩
  have dim : affineDim (singularCone (geometric E.F))=(6:ℕ) := by
    rcases M.base.finite_or_infinite with fin|inf
    · exact (M.finiteBase_singularPlanes present gen fin (by decide)).1
    · exact (sixQuaternary_infiniteBase_singularPlanes M present inf).1
  have proper : ∃ x∈U⊔V,gradientAt (geometric E.F) x≠0 := by
    by_contra! dead
    have all : ((baseSpace D:Set _))⊆singularCone (geometric E.F) := fun x hx ↦
      ⟨flat x (hull ▸ hx),fun i ↦ congrFun (dead x (hull ▸ hx)) i⟩
    have d := affineDim_mono all
    rw [subspace_affineDim,baseSpace_finrank,rd,dim] at d
    norm_num at d
  have sel := gradient_twoHyperplanes (endpoint_geometricHomogeneous E) U V (by rw [ru,rI]) (by rw [rv,rI])
    (fun x hx ↦ funext (sU hx).2) (fun x hx ↦ funext (sV hx).2) proper
  have gr (x : Vec k 10) (hx : x∈D) : gradientAt E.F x=0 ↔ x∈I := by
    let y := extendVec φ x
    have into : y∈U⊔V := hull ▸ (Submodule.subset_span ⟨x,hx,rfl⟩ : y∈baseSpace D)
    have imm : extendVec σ.toRingHom y=y := funext fun i ↦ σ.commutes (x i)
    have both : y∈V ↔ y∈U := by
      constructor
      · rintro ⟨w,hw,eq⟩
        have same : w=y := funext fun i ↦ σ.injective ((congrFun eq i).trans (congrFun imm i).symm)
        exact same ▸ hw
      · intro h
        exact ⟨y,h,imm⟩
    have geo : gradientAt (geometric E.F) y=extendVec φ (gradientAt E.F x) := by
      funext i
      change eval (φ ∘ x) (pderiv i (map φ E.F))=φ (eval x (pderiv i E.F))
      rw [pderiv_map,map_eval]
    have gz : gradientAt E.F x=0 ↔ gradientAt (geometric E.F) y=0 := by
      rw [geo]
      constructor
      · rintro h; rw [h]; exact funext fun i ↦ φ.map_zero
      · exact fun h ↦ funext fun i ↦ φ.injective ((congrFun h i).trans φ.map_zero.symm)
    rw [gz,sel y into,←planeFieldPoints_extension (L:=K) I]
    change (y∈U ∨ y∈V) ↔ y∈baseSpace I
    rw [core]
    change (y∈U ∨ y∈V) ↔ y∈U ∧ y∈V
    simp [both]
  have inc : I≤D := by
    rw [←planeFieldPoints_extension (L:=K) I,←planeFieldPoints_extension (L:=K) D]
    change planeFieldPoints k (baseSpace I)≤planeFieldPoints k (baseSpace D)
    rw [core,hull]; exact fun _ h ↦ (show U≤U⊔V from le_sup_left) h.1
  obtain ⟨W,disj,sum⟩ := IsModularLattice.exists_disjoint_and_sup_eq inc
  have ranks := Submodule.finrank_sup_add_finrank_inf_eq I W
  rw [sum,disj.eq_bot,finrank_bot,add_zero,ri,rd] at ranks
  let b := finBasisOfFinrankEq k W (show finrank k W=2 by omega)
  obtain ⟨A,c,sy,unit,nz,form⟩ := sixQuaternary_gradientBinaryPencil E li gen U V sU sV
    (fun h ↦ dif (Submodule.eq_of_le_of_finrank_eq h (ru.trans rv.symm)))
    (fun h ↦ dif (Submodule.eq_of_le_of_finrank_eq h (rv.trans ru.symm)).symm) flat I D W core hull rd sum b
  have van (x) (hx : x∈D) : eval x E.F=0 := φ.injective <|
    (MvPolynomial.map_eval φ x E.F).trans ((flat _ (hull ▸ (Submodule.subset_span ⟨x,hx,rfl⟩ :
      extendVec φ x∈baseSpace D))).trans φ.map_zero.symm)
  refine ⟨I,D,W,b,A,c,ri,rd,disj,sum,van,gr,sy,unit,nz,fun w ↦ ⟨fun root ↦ ?_,?_⟩,form⟩
  · have hw : frameEmbedding b w∈W := (b.equivFun.symm w).property
    have hwD : frameEmbedding b w∈D := sum ▸ (show W≤I⊔W from le_sup_right) hw
    have hwI := (gr _ hwD).mp (funext fun i ↦ (form i w).trans (by rw [root,mul_zero]; rfl))
    apply frameEmbedding_injective b
    rw [map_zero]
    exact (Submodule.mem_bot k).mp (disj.eq_bot ▸ (show frameEmbedding b w∈I⊓W from ⟨hwI,hw⟩))
  · rintro rfl
    simp [quad,dot]

/-- Completing the square identifies an anisotropic binary matrix with
a scalar times the norm on a nonsplit quadratic algebra. -/
theorem binaryAnisotropic_normCoordinates {k : Type} [Field k] (A : Mat k 2) (sym : A.IsSymm)
    (anis : ∀ w,quad A w=0 → w=0) :
    ∃ (δ a : k) (e : Vec k 2 ≃ₗ[k] QuadraticAlgebra k δ 0),
      ¬IsSquare δ ∧ a≠0 ∧ ∀ w,quad A w=a*(e w).norm := by
  let a := A 0 0
  have na : a≠0 := by
    intro zero
    have van : quad A ![1,0]=0 := by simpa [quad,dot,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using zero
    exact one_ne_zero (congrFun (anis _ van) 0)
  let b := A 0 1/a
  let δ := b^2-A 1 1/a
  let e : Vec k 2 ≃ₗ[k] QuadraticAlgebra k δ 0 := {
    toFun := fun w ↦ ⟨w 0+b*w 1,w 1⟩
    invFun := fun z ↦ ![z.re-b*z.im,z.im]
    left_inv := fun w ↦ funext fun i ↦ by fin_cases i <;> simp
    right_inv := fun z ↦ by ext <;> simp
    map_add' := fun x y ↦ by ext <;> simp [mul_add]; ring
    map_smul' := fun c x ↦ by ext <;> simp; ring }
  have form (w : Vec k 2) : quad A w=a*(e w).norm := by
    have mirror : A 1 0=A 0 1 := sym.apply 0 1
    change quad A w=a*(QuadraticAlgebra.norm (⟨w 0+b*w 1,w 1⟩:QuadraticAlgebra k δ 0))
    simp only [quad,dot,Matrix.mulVec,dotProduct,Fin.sum_univ_two,mirror,QuadraticAlgebra.norm_def,
      zero_mul,add_zero]
    dsimp only [b,δ,a]
    change A 0 0≠0 at na
    field_simp
    ring
  refine ⟨δ,a,e,?_,na,form⟩
  rintro ⟨r,hr⟩
  let z : QuadraticAlgebra k δ 0 := ⟨r,1⟩
  have van : z.norm=0 := by simp [QuadraticAlgebra.norm_def,z,hr]
  have w0 := anis _ ((form (e.symm z)).trans (by rw [e.apply_symm_apply,van,mul_zero]))
  have z0 : z=0 := e.symm.map_eq_zero_iff.mp w0
  exact one_ne_zero (congrArg QuadraticAlgebra.im z0)

/-- On each ground-field translate of the complementary two-space,
the only quadratic term of the cubic is a multiple of one field norm.
Its coefficient is the same linear form on every translate. -/
theorem sixOutput_movingNormBlock {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:Alg k)]
    (E : Endpoint k 10 6 4) (li : LinearIndependent (Alg k) E.H)
    (gen : (endpointNormalForms E li).genericallyFinite)
    (moving : ∃ τ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction 10 τ (geometricEndpointFreePlane E)≠geometricEndpointFreePlane E) :
    ∃ (I D W : Submodule k (Vec k 10)) (b : Basis (Fin 2) k W) (δ : k)
      (e : Vec k 2 ≃ₗ[k] QuadraticAlgebra k δ 0) (c : Vec k 10),
      ¬IsSquare δ ∧ finrank k I=5 ∧ finrank k D=7 ∧ Disjoint I W ∧ I⊔W=D ∧
      (∀ x∈D,gradientAt E.F x=0 ↔ x∈I) ∧ c≠0 ∧
      (∀ (i : Fin 10) (w : Vec k 2),eval (frameEmbedding b w) (pderiv i E.F)=c i*(e w).norm) ∧
      ∀ y w,eval (y+frameEmbedding b w) E.F=eval y E.F+dot (frameEmbedding b w) (gradientAt E.F y)+dot y c*(e w).norm := by
  obtain ⟨I,D,W,b,A,c,ri,rd,disj,sum,van,exactCore,sym,_,nz,anis,form⟩ :=
    sixOutput_movingAnisotropicPencil E li gen moving
  obtain ⟨δ,a,e,ns,na,read⟩ := binaryAnisotropic_normCoordinates A sym fun w ↦ (anis w).mp
  have grad (i) (w) : eval (frameEmbedding b w) (pderiv i E.F)=(a • c) i*(e w).norm := by
    rw [form,read,Pi.smul_apply,smul_eq_mul];ring
  refine ⟨I,D,W,b,δ,e,a • c,ns,ri,rd,disj,sum,exactCore,smul_ne_zero na nz,grad,?_⟩
  intro y w
  have hw : frameEmbedding b w∈W := (b.equivFun.symm w).property
  have slope : gradientAt E.F (frameEmbedding b w)=(e w).norm • (a • c) := funext fun i ↦
    (grad i w).trans (mul_comm ..)
  have hom := IsHomogeneous.of_map (algebraMap k (Alg k)).injective (endpoint_geometricHomogeneous E)
  rw [cubicMixedAddition hom,van (frameEmbedding b w) (sum ▸ (show W≤I⊔W from le_sup_right) hw),
    eval_polar_eq_dot_gradient,eval_polar_eq_dot_gradient,slope]
  change _ + 0 + (_ ⬝ᵥ _) + (_ ⬝ᵥ _) = _
  rw [dotProduct_smul,smul_eq_mul]
  simp only [dot,dotProduct]
  ring

end DimensionGrowth
