/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveHessian
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianWitness
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRayFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import Mathlib.Algebra.MvPolynomial.Funext

/-! The normal plane of the five-output family is determined over the
ground field: its full inverse image is the rank-at-most-six Hessian
locus, while every point outside has Hessian rank at least eight. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n r : ℕ}

omit [CharZero k] in
/-- An invariant hyperplane section with translation directions E has
Hessian rank at most the codimension of E plus one along the section. -/
theorem invariantSection_hessianRank_of_infinite [Infinite k] [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {H E : Submodule k (Vec k n)} (inv : invariantSection F H E) {x : Vec k n} (hx : x∈H) :
    (hessian F x).rank+finrank k E≤n+1 := by
  let M := hessian F x
  let P := M.mulVecLin.comp E.subtype
  have inc : P.range≤coordinateAnnihilator H := by
    rintro _ ⟨v,rfl⟩
    apply (mem_coordinateAnnihilator ..).mpr
    intro y hy
    let q := polar F (v:Vec k n)
    have vanish {u} (hu : u∈H) : eval u q=0 := invariantSection_polar_vanish inv v.property hu
    have pair := quadric_normalIncrement (cubicPolar_homogeneous hom (v:Vec k n)) y x
    rw [vanish (H.add_mem hy hx),vanish hy,vanish hx,zero_add,add_zero] at pair
    change (hessian F x*ᵥ(v:Vec k n)) ⬝ᵥ y=0
    rw [cubicHessian_mul_swap hom x,←cubicHessianMap_apply hom (v:Vec k n)]
    exact pair.symm
  have ann := coordinateAnnihilator_rank H
  have annOne : finrank k (coordinateAnnihilator H)=1 := Nat.add_left_cancel (ann.trans inv.1.symm)
  have image : finrank k P.range≤1 := (Submodule.finrank_mono inc).trans_eq annOne
  have ker : P.ker.map E.subtype≤M.mulVecLin.ker := by rintro _ ⟨v,hv,rfl⟩;exact hv
  have sub := Submodule.finrank_mono ker
  rw [←(Submodule.equivMapOfInjective E.subtype E.subtype_injective P.ker).finrank_eq] at sub
  have a := P.finrank_range_add_finrank_ker
  have b := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at b
  change finrank k P.ker≤finrank k M.mulVecLin.ker at sub
  change M.rank+finrank k M.mulVecLin.ker=n at b
  change finrank k P.range+finrank k P.ker=finrank k E at a
  change M.rank+finrank k E≤n+1
  omega

/-- The characteristic-zero specialization for a section with translation directions. -/
theorem invariantSection_hessianRank {F : Poly k n} (hom : F.IsHomogeneous 3)
    {H E : Submodule k (Vec k n)} (inv : invariantSection F H E) {x : Vec k n} (hx : x∈H) :
    (hessian F x).rank+finrank k E≤n+1 :=
  invariantSection_hessianRank_of_infinite hom inv hx

/-- The free directions of any normal presentation form a totally
isotropic subspace of every cubic Hessian. -/
theorem normalModel_hessian_rank_le {f t : ℕ} (F : Poly k n) (hom : F.IsHomogeneous 3)
    (M : NormalForms k t f) (model : M.hasModel F) (x : Vec k n) : (hessian F x).rank≤2*t := by
  obtain ⟨L,_,form⟩ := model
  let N := (LinearMap.snd k (Vec k f) (Vec k t)).comp L
  let Z := hessian F x
  have iso (u) (hu : u∈N.ker) (v) (hv : v∈N.ker) : v ⬝ᵥ Z*ᵥu=0 := by
    have val := normalModel_mixedPair hom M L form x u v hu
    rw [show (L v).2=0 from hv] at val
    change dot v (hessian F x*ᵥu)=0
    simpa [polar] using val
  have rad : restrictedMatrixRadical Z ⊤=Z.mulVecLin.ker := by
    ext v
    rw [mem_restrictedMatrixRadical]
    simp only [Submodule.mem_top,true_and,forall_const,LinearMap.mem_ker,Matrix.mulVecLin_apply]
    refine ⟨fun all ↦ funext fun i ↦ ?_,fun zero _ ↦ by simp [zero,dot]⟩
    simpa [dot,Pi.single_apply,dotProduct] using all (Pi.single i 1)
  have dim := restrictedMatrix_isotropicDimension Z N.ker ⊤ le_top iso
  rw [rad,finrank_top,finrank_fin_fun] at dim
  have rk := Z.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at rk
  have width := N.finrank_range_add_finrank_ker
  have cap : finrank k N.range≤t := N.range.finrank_le.trans_eq (finrank_fin_fun k)
  rw [finrank_fin_fun] at width
  change finrank k N.ker+finrank k N.ker≤n+finrank k Z.mulVecLin.ker at dim
  change Z.rank+finrank k Z.mulVecLin.ker=n at rk
  change Z.rank≤2*t
  omega

private theorem high_off_plane (F : Poly k n) (hom : F.IsHomogeneous 3) (M : NormalForms k 4 5)
    (model : M.hasModel F) (conic : M.vanishesOnPlaneConic r) :
    ∃ H : Submodule k (Vec k n),finrank k H+1=n ∧ ∀ x,x∉H → 8≤(hessian F x).rank := by
  obtain ⟨e,jac⟩ := planeConicFive_jacobian M conic
  obtain ⟨L,onto,values⟩ := model
  let a := (LinearMap.proj 0 : Vec k 4 →ₗ[k] k).comp (e.symm.toLinearMap.comp ((LinearMap.snd k _ _).comp L))
  have nz : a≠0 := by
    obtain ⟨x,hx⟩ := onto (0,e (Pi.single 0 1))
    intro zero
    have val : e.symm (L x).2 0=0 := DFunLike.congr_fun zero x
    simp [hx] at val
  refine ⟨a.ker,(Module.Dual.finrank_ker_add_one_of_ne_zero nz).trans (finrank_fin_fun k),fun x hx ↦ ?_⟩
  obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have section_eq (z) : L (R z)=z := DFunLike.congr_fun right z
  let C := MovingEightRayFrame.split (k:=k) 5 4
  let P := C.symm.toLinearMap.comp L
  let S := R.comp C.toLinearMap
  let G := linearPullback S F
  have homG : G.IsHomogeneous 3 := homogeneous_linearPullback S hom
  have form (z) : eval z G=dot (C z).1 (M.mapValue (C z).2)+eval (C z).2 M.residual := by
    rw [show eval z G=eval (R (C z)) F from eval_linearPullback S z F,values,section_eq]
  have lift : F=linearPullback P G := MvPolynomial.funext fun z ↦ by rw [eval_linearPullback,form,values];simp [P]
  have h := normalModel_displacementCrossRank M G homG C form (P x)
  have rank := jac (e.symm (L x).2) hx
  rw [e.apply_symm_apply] at rank
  rw [lift,cubicHessian_rank_surjectivePullback P (C.symm.surjective.comp onto) homG]
  simpa [P,rank] using h

omit [CharZero k] in
/-- On the marked hyperplane the four linear multiples vanish, leaving four
translation directions for the hyperplane section in the effective model. -/
theorem planeConicFive_lowOnPlane [Infinite k] [NeZero (2:k)] (F : Poly k n) (hom : F.IsHomogeneous 3) (A : Mat k 3) (G : Poly k 4)
    (L : Vec k n →ₗ[k] Vec k 5 × Vec k 4) (sur : Function.Surjective L)
    (form : ∀ x,eval x F=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G) :
    ∃ H : Submodule k (Vec k n),finrank k H+1=n ∧ (∀ x,x∈H ↔ (L x).2 0=0) ∧
      ∀ x∈H,(hessian F x).rank≤6 := by
  let N := (LinearMap.snd k (Vec k 5) (Vec k 4)).comp L
  let C := (LinearMap.proj 0 : Vec k 5 →ₗ[k] k).comp ((LinearMap.fst k _ _).comp L)
  let P := C.vecCons N
  let a := (LinearMap.proj 0 : Vec k 4 →ₗ[k] k).comp N
  have nz : a≠0 := by
    obtain ⟨v,hv⟩ := sur (0,Pi.single 0 1)
    intro zero
    have eq : (L v).2 0=0 := DFunLike.congr_fun zero v
    simp [hv] at eq
  have dim := (Module.Dual.finrank_ker_add_one_of_ne_zero nz).trans (finrank_fin_fun k)
  have norm {v : Vec k n} (hv : v∈P.ker) : (L v).2=0 := funext fun j ↦ congrFun (show P v=0 from hv) j.succ
  have inv : invariantSection F a.ker P.ker := by
    refine ⟨dim,fun v hv ↦ congrFun (norm hv) 0,fun x hx v hv ↦ ?_⟩
    have h0 : (L x).2 0=0 := hx
    have coeff : (L v).1 0=0 := congrFun (show P v=0 from hv) 0
    rw [form,form,map_add,Prod.snd_add,norm hv,add_zero,Prod.fst_add]
    simp [planeConicFiveValues,dot,Fin.sum_univ_succ,h0,coeff]
  have size := P.finrank_range_add_finrank_ker
  have cap := P.range.finrank_le
  rw [finrank_fin_fun] at size cap
  refine ⟨a.ker,dim,fun _ ↦ Iff.rfl,fun x hx ↦ ?_⟩
  have rank := invariantSection_hessianRank_of_infinite hom inv hx
  omega

/-- For any normalized geometric presentation of this family the normal
hyperplane descends. Its points have Hessian rank at most six, and the
complement has rank at least eight, for every ternary conic rank. -/
theorem planeConicFive_groundHyperplane {K : Type} [Field K] [CharZero K] (F : Poly K n) (hom : F.IsHomogeneous 3)
    (shape : geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic r)
    (A : Mat (Alg K) 3) (G : Poly (Alg K) 4) (L : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 5 × Vec (Alg K) 4)
    (sur : Function.Surjective L) (form : ∀ x,eval x (geometric F)=dot (L x).1 (planeConicFiveValues A (L x).2)+eval (L x).2 G) :
    ∃ H : Submodule K (Vec K n),finrank K H+1=n ∧ (∀ x,x∈baseSpace H ↔ (L x).2 0=0) ∧
      (∀ x∈baseSpace H,(hessian (geometric F) x).rank≤6) ∧ ∀ x,x∉baseSpace H → (hessian (geometric F) x).rank=8 := by
  obtain ⟨M,model,conic⟩ := shape
  obtain ⟨W,dim,marked,low⟩ := planeConicFive_lowOnPlane (geometric F) (hom.map _) A G L sur form
  obtain ⟨V,dV,high⟩ := high_off_plane (geometric F) (hom.map _) M model conic
  have inc : W≤V := by
    intro x hx
    by_contra off
    have := low x hx
    have := high x off
    omega
  have equal := Submodule.eq_of_le_of_finrank_eq inc (show finrank (Alg K) W=finrank (Alg K) V by omega)
  subst V
  have fixed (σ : Alg K ≃ₐ[K] Alg K) : geometricPlaneAction n σ W=W := by
    apply Submodule.eq_of_le_of_finrank_eq _ (geometricPlaneAction_finrank σ _)
    rintro _ ⟨x,hx,rfl⟩
    by_contra off
    have big : 8≤(hessian (geometric F) (extendVec σ.toRingHom x)).rank := high _ off
    have back := hessianRank_extendPoint σ.symm.toRingHom (geometric F) (extendVec σ.toRingHom x)
    have fm : MvPolynomial.map σ.symm.toRingHom (geometric F)=geometric F := by
      rw [geometric,MvPolynomial.map_map,show σ.symm.toRingHom.comp (algebraMap K (Alg K))=algebraMap K (Alg K) from RingHom.ext σ.symm.commutes]
    have vec : extendVec σ.symm.toRingHom (extendVec σ.toRingHom x)=x := funext fun i ↦ σ.symm_apply_apply (x i)
    rw [fm,vec] at back
    have small := low x hx
    exact (by omega : False)
  let H := planeFieldPoints K W
  have desc : baseSpace H=W := baseSpace_of_galoisStable W (fun σ ↦ congrArg SetLike.coe (fixed σ))
  refine ⟨H,?_,desc ▸ marked,desc ▸ low,fun x hx ↦ ?_⟩
  · rwa [←baseSpace_finrank H,desc]
  · exact le_antisymm (normalModel_hessian_rank_le _ (hom.map _) M model x) (high x (desc ▸ hx))

end DimensionGrowth
