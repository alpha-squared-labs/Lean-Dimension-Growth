/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRationalFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.TrilinearFreePlane
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseOutputChange
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitRulingChart

/-! The two geometric skew base lines of `Claim.skewLinesOrConic` give a ground-field
free plane and four rational quadratic outputs. The cubic on the
complement is retained, including when Frobenius interchanges the lines. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Normalize the four quadrics while transporting the residual by the
same change of variables. -/
theorem twoSkew_tensorModel {k : Type} [Field k] [Infinite k] [NeZero (2:k)] {n : ℕ} {F : Poly k n}
    (N : NormalForms k 4 4) (presentation : N.hasModel F) (skew : twoSkew N.base) :
    ∃ M : NormalForms k 4 4, M.hasModel F ∧ ∀ x,M.mapValue x=segreFourValues x := by
  obtain ⟨G,cub,L,onto,val⟩ := twoSkew_segrePresentation_of_odd _ N presentation skew
  obtain ⟨P,outputs⟩ := segreNormalExists k
  exact ⟨{P with residual:=G,cubic:=cub},⟨L,onto,fun x ↦ by
    change eval x F=dot (L x).1 (P.mapValue (L x).2)+eval (L x).2 G
    rw [outputs]; exact val x⟩,outputs⟩

/-- The split geometric tensor and its arbitrary residual at a residue prime. -/
theorem twoSkew_residueModel {k : Type} [Field k] [NeZero (2:Alg k)] {n : ℕ} {F : Poly k n}
    (geom : geomNormal F 4 4 (fun M ↦ twoSkew M.base)) :
    ∃ M : NormalForms (Alg k) 4 4, M.hasModel (geometric F) ∧ ∀ x,M.mapValue x=segreFourValues x := by
  obtain ⟨N,presentation,skew⟩ := geom
  exact twoSkew_tensorModel N presentation skew

/-- Over the actual finite field the residual is the cubic restricted
to a rational complement of the free plane. The two geometric rulings
only enter through the independent normal and output changes S,V. -/
theorem twoSkew_residueFrame {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k 8) (hom : F.IsHomogeneous 3) (geom : geomNormal F 4 4 (fun M ↦ twoSkew M.base)) :
    ∃ (e : Vec k 8 ≃ₗ[k] (Vec k 4 × Vec k 4)) (H : NormalForms k 4 4) (N : NormalForms (Alg k) 4 4),
      ∃ (S V : Vec (Alg k) 4 ≃ₗ[Alg k] Vec (Alg k) 4),
      (∀ i,N.outputs i=geometric (H.outputs i)) ∧ (∀ x,V (N.mapValue x)=segreFourValues (S x)) ∧
      (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) ∧
      SegreEndpointGeometry N ∧ dimAtMost {x | N.mapValue x=0} 2 := by
  classical
  let K := Alg k
  let φ := algebraMap k K
  have two : (2:K)≠0 := by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))
  have three : (3:K)≠0 := by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (3:k))
  let : NeZero (2:K) := ⟨two⟩
  obtain ⟨M,⟨L,onto,val⟩,tensor⟩ := twoSkew_residueModel geom
  have dims : finrank K (Vec K 8)=finrank K (Vec K 4 × Vec K 4) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let E : Endpoint k (4+4) 4 4 :=
    ⟨F,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,val⟩
  obtain ⟨e,dirs⟩ := fullRationalEndpointFrame E (trilinear_freePlane_descends E tensor two)
  obtain ⟨A,S,free,transverse⟩ := fullRationalEndpointBlocks E e dirs
  obtain ⟨_,h,g,_,form,agree⟩ := rationalEndpointDirections_model E e dirs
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
  let R := e.symm.toLinearMap.comp (LinearMap.inr k (Vec k 4) (Vec k 4))
  let G := linearPullback R F
  have hc := homogeneous_linearPullback R hom
  let H : NormalForms k 4 4 := ⟨q,homq,ind,G,hc⟩
  let N : NormalForms K 4 4 := ⟨Q,homQ,indQ,geometric G,hc.map φ⟩
  have unit : IsUnit A₀ᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_transpose];exact reg A)
  let V := LinearEquiv.ofBijective A₀ᵀ.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr unit,Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩
  have compat (x : Vec K 4) : V.symm (N.mapValue x)=M.mapValue (S x) := by
    apply V.injective
    rw [V.apply_symm_apply]
    change N'.mapValue x=A₀ᵀ *ᵥ M.mapValue (S x)
    simpa only [S₀,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap] using values x
  refine ⟨e,H,N,S,V.symm,fun i ↦ (over i).symm,
    fun x ↦ (compat x).trans (tensor _),?_,segreEndpointGeometry_of_geometricFrame N M S V.symm compat tensor two three,?_⟩
  · intro a x
    have v : H.mapValue x=h x := funext fun i ↦ φ.injective ((MvPolynomial.map_eval φ x (q i)).trans
      ((congrArg (eval _) (over i)).trans (lift x i).symm))
    have residual : eval x H.residual=g x := by
      rw [show H.residual=linearPullback R F from rfl,eval_linearPullback]
      change eval (e.symm (0,x)) F=g x
      simpa only [show dot (0:Vec k 4) (h x)=0 from zero_dotProduct _,zero_add] using form 0 x
    rw [v,residual]
    exact form a x
  · have zero : {x | N.mapValue x=0}=S.toLinearMap ⁻¹' {x | segreFourValues x=0} := by
      ext x
      change N.mapValue x=0 ↔ segreFourValues (S x)=0
      rw [←tensor,←compat,V.symm.map_eq_zero_iff]
    rw [zero]
    apply dimAtMost_of_affineDim_le
    rw [affineDim_surjection_preimage _ S.surjective,S.ker]
    simpa using affineDim_le_of_dimAtMost (d:=2) (segreFour_zeroFibre_dimension (k:=K))

end DimensionGrowth
