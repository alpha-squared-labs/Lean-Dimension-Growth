/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreNonoppositeGeometry
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreDisplacementRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.TrilinearFreePlane
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneBound
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointQuadraticCoefficients
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseOutputChange
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RationalEndpointShear
import Mathlib.Algebra.MvPolynomial.Funext

/-! A rank-one determinant section has a rational free plane even when
Frobenius exchanges its two binary factors. In a rational adapted basis
the quadratic coefficients descend, and the geometric row estimates
apply after two independent linear changes over the algebraic closure. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Second differences of the rational point values recover a rational
quadratic polynomial, also over the field of three elements. -/
theorem rationalHomogeneousQuadratic_of_values {n : ℕ} [NeZero (2:k)] (g : Vec k n → k)
    (Q : Poly (Alg k) n) (hom : Q.IsHomogeneous 2)
    (over : ∀ x,algebraMap k (Alg k) (g x)=eval (extendVec (algebraMap k (Alg k)) x) Q) :
    ∃ q : Poly k n,q.IsHomogeneous 2 ∧ geometric q=Q := by
  let ι := algebraMap k (Alg k)
  have two : (2:Alg k)≠0 := by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))
  obtain ⟨A,sym,_,diag⟩ := quadric_gradient hom
  let D := (2:Alg k)⁻¹ • A
  have value (x) : quad D x=eval x Q := by
    change x ⬝ᵥ (((2:Alg k)⁻¹ • A) *ᵥ x)=_
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul,show x ⬝ᵥ (A *ᵥ x)=_ from diag x,inv_mul_cancel_left₀ two]
  obtain ⟨B,_,_,_,eq,_,_⟩ := endpointQuadratic_coefficientsDescend ι (NeZero.ne (2:k)) g D 0 0 (sym.smul _)
    (fun x ↦ by simpa only [value,show dot (0:Vec (Alg k) n) (extendVec ι x)=0 from zero_dotProduct _,add_zero]
      using over x)
  let q : Poly k n := ∑ i,X i*linForm (B i)
  refine ⟨q,(homogeneousSubmodule (Fin n) k 2).sum_mem (fun i _ ↦ (isHomogeneous_X k i).mul
    (show (linForm (B i)).IsHomogeneous 1 from IsHomogeneous.sum _ _ _ fun j _ ↦ (isHomogeneous_X k j).C_mul _)),?_⟩
  apply MvPolynomial.funext
  intro x
  rw [←value,←eq]
  simp [q,geometric,linForm,quad,dot,Matrix.mulVec,dotProduct,ι]

set_option maxHeartbeats 650000 in
/-- The residual cubic vanishes after a shear over the actual field.
The two geometric binary factors are retained through the source
and output frames, including when Frobenius exchanges them. -/
theorem trilinear_rationalPureFrame [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (3:k)] (F : Poly k 8)
    (_hom : F.IsHomogeneous 3) (geom : determinantSection (geometric F) 1) :
    ∃ (e : Vec k 8 ≃ₗ[k] (Vec k 4 × Vec k 4)) (H : NormalForms k 4 4) (N : NormalForms (Alg k) 4 4),
      ∃ (S V : Vec (Alg k) 4 ≃ₗ[Alg k] Vec (Alg k) 4),
      (∀ i,N.outputs i=geometric (H.outputs i)) ∧ (∀ x,V (N.mapValue x)=segreFourValues (S x)) ∧
      (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)) ∧
      SegreEndpointGeometry N ∧ dimAtMost {x | N.mapValue x=0} 2 := by
  classical
  let K := Alg k
  let φ := algebraMap k K
  obtain ⟨M,⟨L,onto,val⟩,tensor,pure⟩ := rankOneSection_segreNormal geom
  have dims : finrank K (Vec K 8)=finrank K (Vec K 4 × Vec K 4) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let E : Endpoint k (4+4) 4 4 :=
    ⟨F,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,val⟩
  have two : (2:K)≠0 := by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))
  have three : (3:K)≠0 := by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (3:k))
  obtain ⟨e,dirs⟩ := fullRationalEndpointFrame E (trilinear_freePlane_descends E tensor two)
  obtain ⟨A,S,free,transverse⟩ := fullRationalEndpointBlocks E e dirs
  obtain ⟨_,h,g,_,form,agree⟩ := rationalEndpointDirections_model E e dirs
  obtain ⟨B,shear⟩ := endpointPure_rationalShear E pure e A h g
    (fun x ↦ by simpa only [show dot (0:Vec k 4) (h x)=0 from zero_dotProduct _,zero_add] using form 0 x)
    (fun x i ↦ by
      have fe := free (Pi.single i 1)
      rw [show extendVec φ (Pi.single i (1:k))=Pi.single i 1 from by
        funext j; simp [extendVec,Pi.single_apply,apply_ite]] at fe
      exact (agree x i).trans (congrArg (fun z ↦ dot z.1 _) fe))
  let changeFree : (Vec k 4 × Vec k 4) ≃ₗ[k] (Vec k 4 × Vec k 4) := {
    toFun := fun z ↦ (z.1+B z.2,z.2)
    invFun := fun z ↦ (z.1-B z.2,z.2)
    left_inv := fun z ↦ Prod.ext (add_sub_cancel_right ..) rfl
    right_inv := fun z ↦ Prod.ext (sub_add_cancel ..) rfl
    map_add' := fun z w ↦ Prod.ext (by
      change z.1+w.1+B (z.2+w.2)=(z.1+B z.2)+(w.1+B w.2)
      rw [map_add];abel) rfl
    map_smul' := fun a z ↦ Prod.ext (by
      change a • z.1+B (a • z.2)=a • (z.1+B z.2)
      rw [map_smul,smul_add]) rfl }
  let A₀ := A.toLinearMap.toMatrix'
  let S₀ := S.toLinearMap.toMatrix'
  have reg (T : Vec K 4 ≃ₗ[K] Vec K 4) : IsUnit T.toLinearMap.toMatrix'.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp (fun u v eq ↦
      T.injective (by simpa only [LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap] using eq)))
  obtain ⟨N',_,values,_⟩ := M.changeBlocks A₀ 0 S₀ (reg A) (reg S)
  let Q := N'.outputs
  have homQ : ∀ i,(Q i).IsHomogeneous 2 := N'.quadratic
  have indQ : LinearIndependent K Q := N'.independent
  have evalQ (x : Vec K 4) (i : Fin 4) : eval x (Q i)=dot (A (Pi.single i 1)) (M.mapValue (S x)) := by
    change N'.mapValue x i=_
    rw [values]
    simp only [S₀,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap]
    rfl
  have lift (x : Vec k 4) (i : Fin 4) : φ (h x i)=eval (extendVec φ x) (Q i) := by
    have extAxis : extendVec φ (Pi.single i (1:k))=Pi.single i 1 := by
      funext j;simp [extendVec,Pi.single_apply,apply_ite]
    have ha := free (Pi.single i 1)
    rw [extAxis] at ha
    have eq := agree x i
    change φ (h x i)=dot (E.frame (extendVec φ (e.symm (Pi.single i 1,0)))).1
      (fun j ↦ eval (E.frame (extendVec φ (e.symm (0,x)))).2 (M.outputs j)) at eq
    rw [ha,transverse x] at eq
    exact eq.trans (evalQ _ i).symm
  choose q homq over using fun i ↦ rationalHomogeneousQuadratic_of_values (fun x ↦ h x i) (Q i) (homQ i) (fun x ↦ lift x i)
  have ind : LinearIndependent k q := by
    rw [Fintype.linearIndependent_iff] at indQ ⊢
    intro a zero i
    apply φ.injective
    rw [map_zero]
    apply indQ (fun j ↦ φ (a j)) _ i
    simpa only [←over,smul_eq_C_mul,map_sum,map_mul,map_C,geometric,map_zero,φ] using congrArg (map φ) zero
  let H : NormalForms k 4 4 := ⟨q,homq,ind,0,isHomogeneous_zero ..⟩
  let N : NormalForms K 4 4 := ⟨Q,homQ,indQ,0,isHomogeneous_zero ..⟩
  have unit : IsUnit A₀ᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_transpose];exact reg A)
  let V := LinearEquiv.ofBijective A₀ᵀ.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr unit,Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩
  have compat (x : Vec K 4) : V.symm (N.mapValue x)=M.mapValue (S x) := by
    apply V.injective
    rw [V.apply_symm_apply]
    change N'.mapValue x=A₀ᵀ *ᵥ M.mapValue (S x)
    simpa only [S₀,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap] using values x
  refine ⟨e.trans changeFree,H,N,S,V.symm,fun i ↦ (over i).symm,
    fun x ↦ (compat x).trans (tensor _),?_,segreEndpointGeometry_of_geometricFrame N M S V.symm compat tensor two three,?_⟩
  · intro a x
    have v : H.mapValue x=h x := funext fun i ↦ φ.injective ((MvPolynomial.map_eval φ x (q i)).trans
      ((congrArg (eval _) (over i)).trans (lift x i).symm))
    change eval (e.symm (a-B x,x)) F=dot a (H.mapValue x)
    rw [form,v,shear,show dot (a-B x) (h x) = dot a (h x)-dot (B x) (h x) from sub_dotProduct ..,sub_add_cancel]
  · have zero : {x | N.mapValue x=0}=S.toLinearMap ⁻¹' {x | segreFourValues x=0} := by
      ext x
      change N.mapValue x=0 ↔ segreFourValues (S x)=0
      rw [←tensor,←compat,V.symm.map_eq_zero_iff]
    rw [zero]
    apply dimAtMost_of_affineDim_le
    rw [affineDim_surjection_preimage _ S.surjective,S.ker]
    simpa using affineDim_le_of_dimAtMost (d:=2) (segreFour_zeroFibre_dimension (k:=K))

/-- A rational polynomial presentation with the two-dimensional
geometric zero-output set, uniform in the splitting behaviour. -/
theorem trilinear_rationalPolynomialFrame [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (3:k)] (F : Poly k 8)
    (hom : F.IsHomogeneous 3) (geom : determinantSection (geometric F) 1) :
    ∃ (e : Vec k 8 ≃ₗ[k] (Vec k 4 × Vec k 4)) (H : NormalForms k 4 4) (N : NormalForms (Alg k) 4 4),
      (∀ i,N.outputs i=geometric (H.outputs i)) ∧
      (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) ∧
      SegreEndpointGeometry N ∧ dimAtMost {x | N.mapValue x=0} 2 := by
  obtain ⟨e,H,N,_,_,defined,_,form,geometry,dim⟩ := trilinear_rationalPureFrame F hom geom
  refine ⟨e,{H with residual := 0, cubic := isHomogeneous_zero ..},N,defined,?_,geometry,dim⟩
  intro a x
  exact (form a x).trans (by change _ = _ + eval x 0;rw [map_zero,add_zero];rfl)

end DimensionGrowth
