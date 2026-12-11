/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.ConjugateModels.SixOutputConjugateBaseCube
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPresentation
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPresentation
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient

/-! In the five-plus-two-plus-three presentation the descended eight-plane
maps onto the unique common ternary base line. Translations on it kill
both the binary factor and the two mixed quadrics at its base point. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k]

private theorem conjugate_binary_basePoint [NeZero (2:k)] (F : Poly k 10)
    (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3))) (M : SixPolarBinaryModel k)
    (form : ∀ a w x,eval (e.symm (a,Fin.append w x)) F=dot a (M.ternary.mapValue x)+M.tailValue w x)
    (W : Submodule k (Vec k 10)) (dim : finrank k W=8)
    (inside : ∀ x∈W,M.ternary.mapValue (back (m:=2) (e x).2)=0)
    (translate : ∀ x∈W,∀ y∈W,eval y F=0 → eval (x+y) F=eval x F) :
    ∃ b : Vec k 3,b≠0 ∧ M.ternary.mapValue b=0 ∧ M.factor b=0 ∧ M.linearTerm b=0 := by
  let π := (LinearMap.funLeft k k (Fin.natAdd 2 : Fin 3 → Fin (2+3))).comp
    ((LinearMap.snd k (Vec k 5) (Vec k 5)).comp e.toLinearMap)
  let lift (w : Vec k 2) (x : Vec k 3) := e.symm (0,Fin.append w x)
  have proj (w x) : π (lift w x)=x := by
    change back (m:=2) (e (e.symm (0,Fin.append w x))).2=x
    rw [e.apply_symm_apply]
    exact funext (Fin.append_right w x)
  have onto : Function.Surjective π := fun x ↦ ⟨lift 0 x,proj 0 x⟩
  have dr := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dr
  obtain ⟨b,along⟩ := normalForms_radialBase_of_subsingleton M.ternary (fiveTernary_base_subsingleton M.ternary (by decide))
  let Z := (k ∙ b).comap π
  have inc : W≤Z := fun x hx ↦ along _ (fun i ↦ congrFun (inside x hx) i)
  have dz := quotientComap_finrank π onto (k ∙ b)
  change finrank k (k ∙ b)+finrank k π.ker=finrank k Z at dz
  have atMost : finrank k (k ∙ b)≤1 := (finrank_span_le_card _).trans (by simp)
  have equal : W=Z := Submodule.eq_of_le_of_finrank_le inc (by omega)
  have nb : b≠0 := by
    intro zero
    have dzero : finrank k (k ∙ b)=0 := by simp [zero]
    rw [equal] at dim
    omega
  have inW (w : Vec k 2) (x : Vec k 3) (hx : x∈k ∙ b) : lift w x∈W := by
    rw [equal]
    change π (lift w x)∈k ∙ b
    rwa [proj]
  have atBase := inW 0 b (Submodule.mem_span_singleton_self b)
  have base := inside _ atBase
  change M.ternary.mapValue (π (lift 0 b))=0 at base
  rw [proj] at base
  have sum (w : Vec k 2) : lift 0 b+lift w 0=lift w b := by
    apply e.injective
    simp only [lift,map_add,e.apply_symm_apply,Prod.mk_add_mk,zero_add]
    congr 1
    funext i
    cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
  have zeroG := M.ternary.cubic.eval_smul (0:k) (0:Vec k 3)
  have zeroM (i) := (M.homogeneous i).eval_smul (0:k) (0:Vec k 3)
  have zeroTail (w : Vec k 2) : eval (lift w 0) F=0 := by
    have zm : M.linearTerm 0=0 := funext fun i ↦ by simpa [SixPolarBinaryModel.linearTerm] using zeroM i
    have zg : eval 0 M.ternary.residual=0 := by simpa using zeroG
    rw [form,SixPolarBinaryModel.tailValue,zm,zg]
    simp [dot]
  have cut (w : Vec k 2) : M.factor b*quad M.matrix w+dot (M.linearTerm b) w=0 := by
    have h := translate _ atBase _ (inW w 0 (Submodule.zero_mem _)) (zeroTail w)
    rw [sum,form,form] at h
    have h₀ : quad M.matrix 0=0 := by simp [quad,dot]
    simp [SixPolarBinaryModel.tailValue,h₀,dot] at h
    simpa [dot] using h
  have even (w : Vec k 2) : quad M.matrix (-w)=quad M.matrix w := by
    simp [quad,dot,mulVec_neg]
  have quadZero (w : Vec k 2) : M.factor b*quad M.matrix w=0 := by
    have h := cut (-w)
    rw [even,show dot (M.linearTerm b) (-w)= -dot (M.linearTerm b) w from dotProduct_neg ..] at h
    apply mul_left_cancel₀ (NeZero.ne (2:k))
    linear_combination h+cut w
  obtain ⟨w,unit⟩ := binaryUnit_nonzeroValue M.matrix M.symmetric M.nonsingular (NeZero.ne _)
  have killed := (mul_eq_zero.mp (quadZero w)).resolve_right unit
  refine ⟨b,nb,base,killed,funext fun i ↦ ?_⟩
  have h := cut (Pi.single i 1)
  rw [killed,zero_mul,zero_add] at h
  exact (dotProduct_single_one ..).symm.trans h

/-- A genuine conjugate pair in the remaining six-output family gives a
ground-field polar model whose mixed coefficients vanish at the same
nonzero ternary base point as its binary factor. -/
theorem sixOutput_movingTriple_polarBasePoint [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (2:Alg k)]
    (E : Endpoint k 10 6 4) (li : LinearIndependent (Alg k) E.H)
    (shape : sixOutputTripleAxisSystem (endpointNormalForms E li))
    (moving : ∃ σ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction 10 σ (geometricEndpointFreePlane E)≠geometricEndpointFreePlane E) :
    ∃ (P : Endpoint k 10 6 4) (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3))) (M : SixPolarBinaryModel k) (b : Vec k 3),
      P.F=E.F ∧ P.frame=E.frame ∧ P.H=E.H ∧ P.G=E.G ∧ complexity P.openSet 10 ∧
      (∀ z∈P.normalOpen,(fun i ↦ eval z (P.H i))≠0) ∧
      (∀ x,geomGrid P.openSet x ↔ M.ternary.mapValue (back (m:=2) (e x).2)≠0) ∧
      M.factor≠0 ∧ b≠0 ∧ M.ternary.mapValue b=0 ∧ M.factor b=0 ∧ M.linearTerm b=0 ∧
      ∀ a w x,eval (e.symm (a,Fin.append w x)) E.F=dot a (M.ternary.mapValue x)+M.tailValue w x := by
  obtain ⟨W,dim,base,translate⟩ := sixOutput_conjugate_baseTranslations E li shape moving
  obtain ⟨P,e,M,same,frame,out,res,_,cx,avoid,non,formula,mask⟩ := sixQuaternary_movingBinaryModel E li shape.1.1.2.1 moving
  rw [same] at formula
  have inside (x : Vec k 10) (hx : x∈W) : M.ternary.mapValue (back (m:=2) (e x).2)=0 := by
    by_contra live
    have good := (P.open_eq _).mp ((mask x).mpr live)
    have bad := avoid _ good
    apply bad
    rw [frame]
    exact (base x).mp hx
  obtain ⟨b,nb,zero,fac,mix⟩ := conjugate_binary_basePoint E.F e M formula W dim inside translate
  exact ⟨P,e,M,b,same,frame,out,res,cx,fun z hz ↦ by rw [out]; exact avoid z hz,
    mask,non,nb,zero,fac,mix,formula⟩

end DimensionGrowth
