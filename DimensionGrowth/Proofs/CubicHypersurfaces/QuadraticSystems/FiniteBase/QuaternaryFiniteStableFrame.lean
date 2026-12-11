/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseOriginalDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteBaseOriginalRows
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRationalFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.TrilinearFreePlane
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseOutputChange
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.GenericallyFiniteNormalVertex
import Mathlib.Algebra.MvPolynomial.Funext

/-! A stable free plane supplies a polynomial frame over the residue
field and preserves the finite base and the generic open of finite levels. -/

public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

theorem quaternaryFinite_stableFrame {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:k)] {f : ℕ}
    (F : Poly k (f+4)) (hom : F.IsHomogeneous 3) (M : NormalForms (Alg k) 4 f)
    (model : M.hasModel (geometric F)) (base : M.base.Finite) (gen : M.genericallyFinite)
    (stable : 8≤f ∨ ¬ramifiedResidualBase M) :
    ∃ (e : Vec k (f+4) ≃ₗ[k] (Vec k f × Vec k 4)) (H : NormalForms k 4 f) (N : NormalForms (Alg k) 4 f),
      (∀ i,N.outputs i=geometric (H.outputs i)) ∧ N.base.Finite ∧ N.genericallyFinite ∧
      ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual := by
  classical
  let K := Alg k
  let φ := algebraMap k K
  have two : (2:K)≠0 := by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))
  obtain ⟨L,onto,val⟩ := model
  have dims : finrank K (Vec K (f+4))=finrank K (Vec K f × Vec K 4) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let E : Endpoint k (f+4) f 4 :=
    ⟨F,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,val⟩
  let U := geometricEndpointFreePlane E
  have fixed (σ : K ≃ₐ[k] K) : geometricPlaneAction (f+4) σ U=U := by
    rcases stable with many | no
    · exact eightOutput_freePlane_stable E M.independent two many σ
    apply Submodule.eq_of_le_of_finrank_eq _ (geometricPlaneAction_finrank σ U)
    intro z hz
    change endpointNormalProjection E z=0
    by_contra nz
    obtain ⟨on,res,one,grad⟩ := finiteBase_conjugateNormal_obstruction E M.independent two base σ z hz
    exact no ⟨_,nz,on,res,one,(E.frame z).1,grad⟩
  have descent := baseSpace_of_galoisStable U (fun σ ↦ by
    rw [←endpointAction_image]
    exact congrArg SetLike.coe (fixed σ))
  have rank := congrArg (fun V : Submodule K (Vec K (f+4)) ↦ finrank K V) descent
  rw [baseSpace_finrank] at rank
  obtain ⟨e,dirs⟩ := fullRationalEndpointFrame E (rank.trans (endpointFramePlane_finrank E.frame))
  obtain ⟨A,S,free,transverse⟩ := fullRationalEndpointBlocks E e dirs
  obtain ⟨_,h,g,_,form,agree⟩ := rationalEndpointDirections_model E e dirs
  let A₀ := A.toLinearMap.toMatrix'
  let S₀ := S.toLinearMap.toMatrix'
  have reg {r : ℕ} (T : Vec K r ≃ₗ[K] Vec K r) : IsUnit T.toLinearMap.toMatrix'.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp (fun u v eq ↦
      T.injective (by simpa only [LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap] using eq)))
  obtain ⟨N',_,values,_⟩ := M.changeBlocks A₀ 0 S₀ (reg A) (reg S)
  let Q := N'.outputs
  have homQ : ∀ i,(Q i).IsHomogeneous 2 := N'.quadratic
  have indQ : LinearIndependent K Q := N'.independent
  have evalQ (x : Vec K 4) (i : Fin f) : eval x (Q i)=dot (A (Pi.single i 1)) (M.mapValue (S x)) := by
    change N'.mapValue x i=_
    rw [values]
    simp only [S₀,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap]
    rfl
  have lift (x : Vec k 4) (i : Fin f) : φ (h x i)=eval (extendVec φ x) (Q i) := by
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
  let R := e.symm.toLinearMap.comp (LinearMap.inr k (Vec k f) (Vec k 4))
  let G := linearPullback R F
  have hc := homogeneous_linearPullback R hom
  let H : NormalForms k 4 f := ⟨q,homq,ind,G,hc⟩
  let N : NormalForms K 4 f := ⟨Q,homQ,indQ,geometric G,hc.map φ⟩
  have unit : IsUnit A₀ᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Matrix.det_transpose];exact reg A)
  let V := LinearEquiv.ofBijective A₀ᵀ.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr unit,Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩
  have compat (x : Vec K 4) : N.mapValue x=V (M.mapValue (S x)) := by
    change N'.mapValue x=A₀ᵀ *ᵥ M.mapValue (S x)
    simpa only [S₀,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap] using values x
  obtain ⟨baseN,genN⟩ := M.finiteBase_changeCoordinates N S V compat base gen
  refine ⟨e,H,N,fun i ↦ (over i).symm,baseN,genN,?_⟩
  intro a x
  have v : H.mapValue x=h x := funext fun i ↦ φ.injective ((MvPolynomial.map_eval φ x (q i)).trans
      ((congrArg (eval _) (over i)).trans (lift x i).symm))
  have residual : eval x H.residual=g x := by
      rw [show H.residual=linearPullback R F from rfl,eval_linearPullback]
      change eval (e.symm (0,x)) F=g x
      simpa only [show dot (0:Vec k f) (h x)=0 from zero_dotProduct _,zero_add] using form 0 x
  rw [v,residual]
  exact form a x

/-- The stable geometric model gives an actual residue-field equation on
all original variables, preserving the same finite-base and finite-fibre
conditions on its descended outputs. -/
theorem quaternaryFinite_groundFrame_of_stable {k : Type} [Field k] [Fintype k] {n f : ℕ}
    {F : Poly k n} (char : 3<ringChar k) (geo : geoForm 3 F)
    (geom : geomNormal F 4 f (fun M ↦ M.base.Finite ∧ M.genericallyFinite ∧ (8≤f ∨ ¬ramifiedResidualBase M))) :
    quaternaryFiniteGroundFrame f F := by
  classical
  have odd : (2:k)≠0 := Ring.two_ne_zero (by omega)
  let : NeZero (2:k) := ⟨odd⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr odd⟩
  obtain ⟨_,G,L,onto,eq,geoG,M,model,base,gen,stable⟩ :=
    normalForms_residueQuotient _ (fun M _ h pres hom ↦ M.genericallyFinite_effective pres h.2.1 hom) char geo geom
  obtain ⟨e,H,N,defn,finite,generic,form⟩ := quaternaryFinite_stableFrame G geoG.1 M model base gen stable
  let split := splitEndpointCoordinates k f 4
  let P := (e.trans split.symm).toLinearMap.comp L
  let A := P.toMatrix'
  have ontoA : Function.Surjective A.mulVecLin := by
    rw [show A.mulVecLin=P from LinearMap.mulVecLin_toMatrix' P]
    exact (e.trans split.symm).surjective.comp onto
  refine ⟨A,H,N,ontoA,?_,defn,finite,generic⟩
  have lin (i : Fin (f+4)) : (normalFrameEntry A i).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun j _ ↦ (isHomogeneous_X k j).C_mul _
  have subst {d : ℕ} {q : Poly k 4} (hom : q.IsHomogeneous d) :
      (aeval (normalFrameEntry A ∘ Fin.natAdd f) q).IsHomogeneous d := by
    simpa only [one_mul,Function.comp_def] using hom.aeval _ (fun j ↦ lin (Fin.natAdd f j))
  have size : 3≤Fintype.card k := char.le.trans (Nat.le_of_dvd Fintype.card_pos
    ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  apply geo.1.funext_of_le_card _ _ (by rw [Cardinal.mk_fintype]; exact_mod_cast size)
  · exact (IsHomogeneous.sum _ _ _ fun i _ ↦ (lin _).mul (subst (H.quadratic i))).add (subst H.cubic)
  · intro x
    rw [eq,eval_linearPullback,normalFramePolynomial_eval,show A*ᵥx=P x from LinearMap.toMatrix'_mulVec P x]
    have co : split (P x)=e (L x) := split.apply_symm_apply (e (L x))
    change eval (L x) G=dot (split (P x)).1 (H.mapValue (split (P x)).2)+eval (split (P x)).2 H.residual
    rw [co]
    simpa only [Prod.mk.eta,LinearEquiv.symm_apply_apply] using form (e (L x)).1 (e (L x)).2

end DimensionGrowth
