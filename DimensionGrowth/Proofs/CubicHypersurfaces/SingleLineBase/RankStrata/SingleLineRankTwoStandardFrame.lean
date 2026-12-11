/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineQuadricRankTwoLevels
import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.FourMovingOutputQuadratics
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! The fourth quadratic in the rank-two mixed system can be put in the
form xz+yw by a linear change of the last two transverse coordinates.
All coordinate changes take place over the field of the presentation. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineOrdinaryRuling
variable {k : Type} [Field k]

def rankTwoForms (k : Type) [Field k] : Fin 4 → Poly k 4 :=
  ![X 0^2,X 0*X 1,X 1^2,X 0*X 2+X 1*X 3]

def rankTwoValue (x : Vec k 4) : Vec k 4 :=
  ![x 0^2,x 0*x 1,x 1^2,x 0*x 2+x 1*x 3]

theorem rankTwoForms_eval (x : Vec k 4) (i : Fin 4) :
    eval x (rankTwoForms k i)=rankTwoValue x i := by fin_cases i <;> simp [rankTwoValue,rankTwoForms]

def rankTwoNormal (G : Poly k 4) (hom : G.IsHomogeneous 3) : NormalForms k 4 4 where
  outputs := rankTwoForms k
  quadratic i := by
    fin_cases i
    · exact isHomogeneous_X_pow _ _
    · exact (isHomogeneous_X ..).mul (isHomogeneous_X ..)
    · exact isHomogeneous_X_pow _ _
    · exact ((isHomogeneous_X ..).mul (isHomogeneous_X ..)).add ((isHomogeneous_X ..).mul (isHomogeneous_X ..))
  independent := by
    refine Fintype.linearIndependent_iff.mpr fun c rel i ↦ ?_
    have evalAt (x : Vec k 4) : ∑ j,c j*rankTwoValue x j=0 := by
      simpa only [smul_eq_C_mul,map_sum,map_mul,eval_C,rankTwoForms_eval,map_zero] using congrArg (eval x) rel
    have a : c 0=0 := by simpa [rankTwoValue,Fin.sum_univ_four] using evalAt ![1,0,0,0]
    have b : c 2=0 := by simpa [rankTwoValue,Fin.sum_univ_four] using evalAt ![0,1,0,0]
    fin_cases i
    · exact a
    · simpa [rankTwoValue,Fin.sum_univ_four,a,b] using evalAt ![1,1,0,0]
    · exact b
    · simpa [rankTwoValue,Fin.sum_univ_four,a] using evalAt ![1,0,1,0]
  residual := G
  cubic := hom

def rankTwoNormal_model (G : Poly k 4) (hom : G.IsHomogeneous 3) :
    RankTwoModel (rankTwoNormal G hom) where
  source := splitEndpointCoordinates k 2 2
  output := LinearEquiv.refl ..
  mixed := dotProductEquiv k (Fin 2)
  residual := 0
  residual_zero := rfl
  formula x := by
    change (fun i ↦ eval x (rankTwoForms k i)) = _
    rw [funext (rankTwoForms_eval x)]
    funext i
    fin_cases i <;> first | rfl | {
      change x 0*x 2+x 1*x 3=dot (front (n:=2) x) (back (m:=2) x)+0
      rw [add_zero,show dot (front (n:=2) x) (back (m:=2) x)=_ from Fin.sum_univ_two _]
      rfl }

private def cotranspose {m : ℕ} (A : Vec k m ≃ₗ[k] Vec k m) : Vec k m ≃ₗ[k] Vec k m :=
  ((dotProductEquiv k (Fin m)).trans A.dualMap).trans (dotProductEquiv k (Fin m)).symm

private theorem cotranspose_dot {m : ℕ} (A : Vec k m ≃ₗ[k] Vec k m) (x y : Vec k m) :
    dot (cotranspose A x) y=dot x (A y) :=
  DFunLike.congr_fun ((dotProductEquiv k (Fin m)).apply_symm_apply _) y

/-- The rank-two presentation itself forces its binary residual function
to be represented by a homogeneous quadratic polynomial. -/
theorem RankTwoModel.binaryResidual {M : NormalForms k 4 4} (D : RankTwoModel M) :
    ∃ Q : Poly k 2,Q.IsHomogeneous 2 ∧ ∀ x,eval x Q=D.residual x := by
  let L := D.source.symm.toLinearMap.comp (LinearMap.inl k (Vec k 2) (Vec k 2))
  let f := (LinearMap.proj (3:Fin 4)).comp D.output.toLinearMap
  let c := (dotProductEquiv k (Fin 4)).symm f
  let P := ∑ i,c i • M.outputs i
  have hom : P.IsHomogeneous 2 := (homogeneousSubmodule (Fin 4) k 2).sum_mem fun i _ ↦
    (homogeneousSubmodule (Fin 4) k 2).smul_mem (c i) (M.quadratic i)
  refine ⟨linearPullback L P,homogeneous_linearPullback L hom,fun x ↦ ?_⟩
  have ev : eval (L x) P=dot c (M.mapValue (L x)) := by simp [P,dot,smul_eq_C_mul,NormalForms.mapValue]
  have eq : dot c (M.mapValue (L x))=f (M.mapValue (L x)) :=
    DFunLike.congr_fun ((dotProductEquiv k (Fin 4)).apply_symm_apply f) _
  rw [eval_linearPullback,ev,eq]
  change D.output (M.mapValue (L x)) 3=D.residual x
  rw [D.formula,show D.source (L x)=(x,0) from D.source.apply_symm_apply _]
  simp

/-- One geometric linear change of transverse variables realizes the
standard four quadrics on the entire affine space. -/
theorem RankTwoModel.standardFrame [NeZero (2:k)] {M : NormalForms k 4 4} (D : RankTwoModel M) :
    ∃ J : Vec k 4 ≃ₗ[k] Vec k 4,∀ x,D.output (M.mapValue x)=rankTwoValue (J x) := by
  obtain ⟨Q,hom,val⟩ := D.binaryResidual
  obtain ⟨T,_,_,_,corr⟩ := Pencil.binaryOutput_shear Q hom
  let U := D.mixed.trans (dotProductEquiv k (Fin 2)).symm
  let A := cotranspose U
  have pair (x z : Vec k 2) : dot x (A z)=D.mixed x z := by
    rw [show dot x (A z)=dot (A z) x from dotProduct_comm ..,cotranspose_dot,
      show dot z (U x)=dot (U x) z from dotProduct_comm ..]
    exact DFunLike.congr_fun ((dotProductEquiv k (Fin 2)).apply_symm_apply (D.mixed x)) z
  let f := LinearMap.fst k (Vec k 2) (Vec k 2)
  let g := LinearMap.snd k (Vec k 2) (Vec k 2)
  let L := f.prod (A.toLinearMap.comp g-T.comp f)
  have onto : Function.Surjective L := fun ⟨x,z⟩ ↦
    ⟨(x,A.symm (z+T x)),Prod.ext rfl (by change A (A.symm (z+T x))-T x=z;rw [A.apply_symm_apply,add_sub_cancel_right])⟩
  let E := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr onto,onto⟩
  let J := (D.source.trans E).trans (splitEndpointCoordinates k 2 2).symm
  refine ⟨J,fun t ↦ ?_⟩
  let x := (D.source t).1
  let z := (D.source t).2
  have h (u : Vec k 2) : dot x u=x 0*u 0+x 1*u 1 := Fin.sum_univ_two _
  have mix : dot x (A z-T x)=D.mixed x z+D.residual x := by
    rw [show dot x (A z-T x)=dot x (A z)-dot (T x) x from (dotProduct_sub ..).trans (congrArg (dot x (A z)-·) (dotProduct_comm ..)),pair,
      show dot (T x) x= -eval x Q from corr x,val,sub_neg_eq_add]
  rw [D.formula]
  change ![x 0^2,x 0*x 1,x 1^2,D.mixed x z+D.residual x]=rankTwoValue (Fin.append x (A z-T x))
  funext i
  fin_cases i <;> first | rfl | exact mix.symm.trans (h _)

end DimensionGrowth.SingleLineOrdinaryRuling
