/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeContractedLevels
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import Mathlib.LinearAlgebra.Matrix.Polynomial
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! A pencil through a nonsingular ternary member meets the discriminant
in at most three ground directions. A common-factor level pencil meets
this fixed pencil at one of those directions. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem ternaryQuadric_linearFactor_det_zero {k : Type} [Field k] {Q L : Poly k 3}
    (hom : Q.IsHomogeneous 2) (lin : L.IsHomogeneous 1) (dv : L∣Q) : (quadricHessian k 3 Q).det=0 := by
  obtain ⟨R,eq⟩ := dv
  have top := congrArg (homogeneousComponent 2) (eq.trans (mul_comm ..))
  rw [homogeneousComponent_eq_self hom,component_mul_form lin] at top
  obtain ⟨a,ra⟩ := homogeneous_one (homogeneousComponent_mem 1 R)
  obtain ⟨b,lb⟩ := homogeneous_one lin
  have shape : Q=linForm a*linForm b := by simpa only [ite_eq_left (by decide : 1≤2),Nat.reduceSub,ra,lb] using top
  let P := (Matrix.of ![a,b]).mulVecLin
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show P.ker≠⊥ by
    intro zero
    have dim := P.finrank_range_add_finrank_ker
    have cap := Submodule.finrank_le P.range
    rw [zero,finrank_bot,finrank_fin_fun] at dim
    rw [finrank_fin_fun] at cap
    omega)
  by_contra nz
  let H := quadricHessian k 3 Q
  apply nx
  apply Matrix.mulVec_injective_of_det_ne_zero nz
  rw [mulVec_zero]
  have ea : eval x (linForm a)=0 := by simpa only [linForm,map_sum,map_mul,eval_C,eval_X,dotProduct] using (show a ⬝ᵥ x=0 from congrFun (show P x=0 from hx) 0)
  have eb : eval x (linForm b)=0 := by simpa only [linForm,map_sum,map_mul,eval_C,eval_X,dotProduct] using (show b ⬝ᵥ x=0 from congrFun (show P x=0 from hx) 1)
  funext i
  change H i ⬝ᵥ x=0
  rw [show H i ⬝ᵥ x=eval x (linForm (H i)) by simp [linForm,dotProduct],←(quadricHessian_spec hom).2.1 i,shape,pderiv_mul]
  simp [ea,eb]

theorem ternaryDiscriminant_threeTests {k : Type} [Field k] [Fintype k] (V : Submodule k (Poly k 3))
    (rank : finrank k V=3) (quad : ∀ Q∈V,Q.IsHomogeneous 2) {P : Poly k 3} (vp : P∈V)
    (smooth : (quadricHessian k 3 P).det≠0) : ∃ f : Fin 3 → Poly k 3,(∀ i,f i∈V ∧ f i≠0) ∧
      ∀ w : Vec k 3,(∀ i,eval w (f i)≠0) → {x : Vec k 3 | ∀ Q∈V,eval x Q=eval w Q}.ncard≤8 := by
  classical
  let _ : Module.Finite k V := Submodule.finiteDimensional_of_le (show V≤homogeneousSubmodule (Fin 3) k 2 from quad)
  have np : P≠0 := by rintro rfl;exact smooth (by simp)
  obtain ⟨Q,vq,ind⟩ := Set.not_subset.mp (show ¬V≤k ∙ P from fun sub ↦ by
    have sm := Submodule.finrank_mono sub;rw [finrank_span_singleton np,rank] at sm;omega)
  let H := quadricHessian k 3
  let D := ((Polynomial.X : Polynomial k) • (H P).map Polynomial.C + (H Q).map Polynomial.C).det
  have nz : D≠0 := by
    intro zero
    have lead := Polynomial.coeff_det_X_add_C_card (H P) (H Q)
    change D.coeff _=_ at lead
    exact smooth (by simpa [zero] using lead.symm)
  let S := D.roots.toFinset
  have small : S.card≤3 := (Multiset.toFinset_card_le _).trans (D.card_roots'.trans (Polynomial.natDegree_det_X_add_C_le (H P) (H Q)))
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let member (t : k) := t • P+Q
  have inv (t : k) : member t∈V ∧ member t≠0 := ⟨V.add_mem (V.smul_mem _ vp) vq,
    fun z ↦ ind (Submodule.mem_span_singleton.mpr ⟨-t,by simpa only [neg_smul] using (neg_eq_iff_add_eq_zero.mpr z)⟩)⟩
  let f (i : Fin 3) := if h : i.val<S.card then member (e.symm ⟨i,h⟩).val else P
  have valid (i) : f i∈V ∧ f i≠0 := by dsimp [f];split;exact inv _;exact ⟨vp,np⟩
  refine ⟨f,valid,?_⟩
  intro w live
  have positive : ∃ g∈V,eval w g≠0 := ⟨f 0,(valid 0).1,live 0⟩
  let W := ternaryLevelKernel V w
  have dw := ternaryLevelKernel_rank V quad w positive
  change finrank k W+1=finrank k V at dw
  have sub : W≤V := by rintro _ ⟨c,_,rfl⟩;exact c.property
  have own {g : Poly k 3} (mem : g∈V) (van : eval w g=0) : g∈W := ⟨⟨g,mem⟩,van,rfl⟩
  obtain ⟨fin,num⟩ := ternaryQuadrics_regularBase W (by omega) (fun g hg ↦ quad g (sub hg)) (by
    intro L lin nl
    by_contra! div
    have ev : eval w P≠0 := fun v ↦ smooth (ternaryQuadric_linearFactor_det_zero (quad _ vp) lin (div _ (own vp v)))
    let t := -(eval w Q)/(eval w P)
    have z : eval w (member t)=0 := by simp [member,smul_eq_C_mul,t,div_mul_cancel₀ _ ev]
    have dz := ternaryQuadric_linearFactor_det_zero (quad _ (inv t).1) lin (div _ (own (inv t).1 z))
    have at₀ : D.eval t=(H (member t)).det := by
      change Polynomial.evalRingHom t (Matrix.det _)=_
      rw [(Polynomial.evalRingHom t).map_det]
      apply congrArg Matrix.det
      ext i j
      simp [member,Matrix.map_apply,smul_eq_mul]
      exact mul_comm ..
    have st : t∈S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr (at₀.trans dz))
    let j := e ⟨t,st⟩
    let i : Fin 3 := ⟨j.val,j.isLt.trans_le small⟩
    have fi : f i=member t := by
      rw [show f i=_ from dite_eq_left j.isLt,show (⟨i.val,j.isLt⟩ : Fin S.card)=j from rfl,e.symm_apply_apply]
    exact live i (fi ▸ z))
  exact (ternaryQuadratic_levelCard_of_projectiveBase V (by omega) quad w positive).2 fin num

end DimensionGrowth
