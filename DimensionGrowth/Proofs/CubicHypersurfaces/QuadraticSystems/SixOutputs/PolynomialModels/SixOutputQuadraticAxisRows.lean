/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputQuadraticAxisDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSharpBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputCubicAxisRows
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilIsotropicComponent
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointRows

/-! The marked quadratic coefficient on the geometric exceptional line gives
cancellation for the original cubic at every retained exceptional centre. -/
public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem quadraticAxis_groundPolar (H : NormalForms k 4 6) (a x : Vec k 4) (p : Vec (Alg k) 4)
    (ray : p ∈ (Alg k) ∙ extendVec (algebraMap k (Alg k)) a)
    (criterion : ∀ y,jacobian H.geometricModel.outputs p *ᵥ y=0 →
      y ⬝ᵥ gradientAt H.geometricModel.residual p=0 → H.geometricModel.mapValue y=0)
    (jx : jacobian H.outputs a *ᵥ x=0) (polar : x ⬝ᵥ gradientAt H.residual a=0) :
    H.mapValue x=0 := by
  let φ := algebraMap k (Alg k)
  let y := extendVec φ x
  let v := extendVec φ a
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp ray
  have lift (Q : Poly k 4) (i : Fin 4) : eval v (pderiv i (geometric Q))=φ (eval a (pderiv i Q)) := by
    rw [show pderiv i (geometric Q)=geometric (pderiv i Q) from pderiv_map ..]
    exact (MvPolynomial.map_eval ..).symm
  have J : jacobian H.geometricModel.outputs p=s • (jacobian H.outputs a).map φ := by
    ext i j
    rw [←hs]
    change eval (s • v) (pderiv j (geometric (H.outputs i)))=s*φ (eval a (pderiv j (H.outputs i)))
    rw [(show (pderiv j (geometric (H.outputs i))).IsHomogeneous 1 from (H.geometricModel.quadratic i).pderiv).eval_smul,
      pow_one,lift]
  have zero : (jacobian H.outputs a).map φ *ᵥ y=0 := by
    funext i
    exact (φ.map_mulVec _ x i).symm.trans ((congrArg φ (congrFun jx i)).trans φ.map_zero)
  have jy : jacobian H.geometricModel.outputs p *ᵥ y=0 := by rw [J,smul_mulVec,zero,smul_zero]
  have grad : gradientAt H.geometricModel.residual v=extendVec φ (gradientAt H.residual a) := funext (lift H.residual)
  have qy : y ⬝ᵥ gradientAt H.geometricModel.residual p=0 := by
    rw [←hs,cubicGradient_smul H.geometricModel.cubic,show extendVec (algebraMap k (Alg k)) a=v from rfl,
      grad,dotProduct_smul]
    change _ • ((φ ∘ x) ⬝ᵥ (φ ∘ gradientAt H.residual a))=0
    rw [←φ.map_dotProduct,polar,map_zero,smul_zero]
  have level := criterion y jy qy
  funext i
  exact (map_eq_zero φ).mp ((MvPolynomial.map_eval φ x (H.outputs i)).trans (congrFun level i))

private theorem quadraticAxis_ambientPolar [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k 10) (hom : F.IsHomogeneous 3) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
    (H : NormalForms k 4 6)
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual)
    (axis : Vec k 4) (w : Vec k 10) (flat : ∀ s : k,H.mapValue ((e w).2+s • axis)=H.mapValue (e w).2) :
    w ⬝ᵥ gradientAt F (e.symm (0,axis))=(e w).2 ⬝ᵥ gradientAt H.residual axis := by
  let g := e.symm (0,axis)
  have coord := e.apply_symm_apply ((0:Vec k 6),axis)
  have value (v : Vec k 10) : eval v F=dot (e v).1 (H.mapValue (e v).2)+eval (e v).2 H.residual := by
    simpa only [Prod.mk.eta,e.symm_apply_apply] using form (e v).1 (e v).2
  have plus : H.mapValue ((e w).2+axis)=H.mapValue (e w).2 := by simpa using flat 1
  have minus : H.mapValue ((e w).2-axis)=H.mapValue (e w).2 := by simpa [sub_eq_add_neg] using flat (-1)
  have h := cubic_evenDifference hom w g
  have h' := cubic_evenDifference H.cubic (e w).2 axis
  simp only [eval_polar_eq_dot_gradient] at h h'
  simp only [value,map_add,map_sub,g,coord,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    add_zero,sub_zero,plus,minus] at h
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  change 2*dot w (gradientAt F (e.symm (0,axis)))=2*dot (e w).2 (gradientAt H.residual axis)
  linear_combination h' - h

/-- Uniform nonopposite rows at the actual counting prime for a marked
base direction satisfying the quadratic-coefficient criterion. -/
theorem sixOutput_quadraticAxis_rows :
    SingleLineEffectiveRowsOn 6 (fun _ _ M ↦ sixOutputQuadraticAxisSystem M) := by
  obtain ⟨C,b,pos,estimate⟩ := PureMixedLine.split_oscillatory_rows
  refine ⟨3,21,b,_,C,pos.le,fun a ha ↦ (PureMixedLine.split_cubic_rowBudget a ha).trans (by norm_num),?_⟩
  intro k _ _ F high geo model
  have large : 3 < ringChar k := (le_max_left ..).trans_lt high
  let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
  let : NeZero (3:k) := ⟨fun h ↦ large.not_ge
    (Nat.le_of_dvd (by decide) ((ringChar.spec k 3).mp (by simpa using h)))⟩
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (3:k))⟩
  have size : 3 < Fintype.card k :=
    large.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨e,H,⟨line,_,_,p,np,on,one,criterion⟩,form⟩ := sixOutput_quadraticAxis_rationalFrame geo.1 model
  obtain ⟨T,A,u,z,_,nz,_,values,ker,_,base,_,cover⟩ := sixOutput_groundMixedKernel
    (Finset.univ : Finset k) (by simpa using (show 2 < Fintype.card k by omega)) H line ⟨p,np,on,one⟩
  let axis := T (baseLineCoordinates k z)
  let g := e.symm (0,axis)
  have polar (w : Vec k 10) (active : H.mapValue (e w).2≠0)
      (ray : PureMixedLine.binary (T.symm (e w).2)∈k ∙ u) : w ⬝ᵥ gradientAt F g≠0 := by
    let x := (e w).2
    let t := T.symm x
    have back : T t=x := T.apply_symm_apply x
    have flat (s : k) : H.mapValue (x+s • axis)=H.mapValue x := by
      rw [←back,show T t+s • axis=T (t+s • baseLineCoordinates k z) by rw [map_add,map_smul],values,values]
      simpa only [one_smul,one_pow] using SixOutputMovingLevels.parallelFibre_translate A u z ker t ray 1 s
    have plus : H.mapValue (x+axis)=H.mapValue x := by simpa using flat 1
    have jx : jacobian H.outputs axis *ᵥ x=0 := add_left_cancel (((H.axis_value_add x axis base).symm.trans plus).trans (add_zero _).symm)
    intro vanished
    have qx : x ⬝ᵥ gradientAt H.residual axis=0 := (quadraticAxis_ambientPolar F geo.1 e H form axis w flat).symm.trans vanished
    exact active (quadraticAxis_groundPolar H axis x p (cover p one.le) criterion jx qx)
  obtain ⟨V,rk,fibre⟩ := normalForms_singleLine_zeroFiber H.geometricModel line
  have cod : codimAtLeast {x | H.geometricModel.mapValue x = 0} 2 := by
    refine Or.inr ⟨by decide,?_⟩
    change affineDim (H.geometricModel.fiber 0) ≤ _
    rw [fibre,subspace_affineDim,rk]
  obtain ⟨Z,complexity,codim,mask⟩ := normalOutput_deletedLocus e H H.geometricModel (fun _ ↦ rfl) cod
  refine ⟨Z,complexity,codim,fun ψ nt ↦ ?_⟩
  obtain ⟨S,cert,bound⟩ := estimate k F geo.1 e H T A u z g nz size values ker form
    (congrArg Prod.snd (e.apply_symm_apply (0,axis))) (Or.inr polar) ψ nt (by omega) (by omega)
  refine ⟨S,cert,fun d ↦ ?_⟩
  obtain ⟨a,ha,inside,cap⟩ := bound d
  refine ⟨a,ha,inside,?_⟩
  by_cases zero : front d=0
  · simpa only [zero,ite_true,norm_zero] using (norm_nonneg _).trans cap
  · simpa only [zero,ite_false,mask] using cap

end DimensionGrowth
