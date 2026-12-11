/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollDifferential
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollDifferential

/-! A normal where the four output quadrics have a differential of
rank at least three over the original geometric field. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll
variable {k : Type} [Field k] [NeZero (2:k)]
private theorem transverseMoment {M : NormalForms k 4 4} (D : Frame M) :
    ∃ a : Vec k 2,a≠0 ∧ Function.Injective (D.q.comp (momentDerivative a)) := by
  by_contra! none
  have dim := D.q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr D.ontoQ,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have dimK : finrank k D.q.ker=1 := by omega
  obtain ⟨v,nv⟩ := (finrank_pos_iff_exists_ne_zero (R:=k)).mp (show 0<finrank k D.q.ker by omega)
  have nonzero : v.val≠0 := fun eq ↦ nv (Subtype.ext eq)
  have all (a : Vec k 2) (ha : a≠0) : v.val∈(momentDerivative a).range := by
    obtain ⟨x,nx,hx⟩ : ∃ x : Vec k 2,x≠0 ∧ D.q (momentDerivative a x)=0 := by
      by_contra! h
      apply none a ha
      apply LinearMap.ker_eq_bot.mp
      exact le_antisymm (fun x hx ↦ by by_contra nx;exact h x nx hx) bot_le
    let w := momentDerivative a x
    have nw : w≠0 := fun eq ↦ nx ((momentDerivative_injective a ha) (eq.trans (map_zero _).symm))
    have line : k ∙ w=D.q.ker := Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) (by rw [dimK,finrank_span_singleton nw])
    have member : v.val∈k ∙ w := line.symm ▸ (show v.val∈D.q.ker from v.property)
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp member
    exact hr ▸ (momentDerivative a).range.smul_mem r ⟨x,rfl⟩
  obtain ⟨x,hx⟩ := all ![1,0] (fun h ↦ one_ne_zero (congrFun h 0))
  obtain ⟨y,hy⟩ := all ![0,1] (fun h ↦ one_ne_zero (congrFun h 1))
  obtain ⟨z,hz⟩ := all ![1,1] (fun h ↦ one_ne_zero (congrFun h 0))
  have v0 : v.val 0=0 := by simpa [momentDerivative,binaryMomentPolar] using (congrFun hy 0).symm
  have v2 : v.val 2=0 := by simpa [momentDerivative,binaryMomentPolar] using (congrFun hx 2).symm
  have z0 : z 0=0 := by simpa [momentDerivative,binaryMomentPolar,v0,NeZero.ne (2:k)] using congrFun hz 0
  have z1 : z 1=0 := by simpa [momentDerivative,binaryMomentPolar,v2,NeZero.ne (2:k)] using congrFun hz 2
  have v1 : v.val 1=0 := by simpa [momentDerivative,binaryMomentPolar,z0,z1] using (congrFun hz 1).symm
  apply nonzero
  funext i;fin_cases i <;> assumption

theorem Frame.exists_largeJacobian {M : NormalForms k 4 4} (D : Frame M) :
    ∃ p : Vec k 4,3≤(jacobian M.outputs p).rank := by
  obtain ⟨a,ha,inj⟩ := transverseMoment D
  let p := D.source.symm (liftDirection a 0)
  let T : Vec k 3 →ₗ[k] Vec k 4 := LinearMap.pi
    ![0,LinearMap.proj 0,LinearMap.proj 1,LinearMap.proj 2]
  let A := ((jacobian M.outputs p).mulVecLin.comp D.source.symm.toLinearMap).comp T
  have inject : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    let y : Vec k 2 := ![x 0,x 1]
    have coords : T x=liftDirection y (x 2) := by funext i;fin_cases i <;> rfl
    have eq := D.differential p y (x 2)
    dsimp only at eq
    rw [show D.source p=liftDirection a 0 from D.source.apply_symm_apply _,lift_base,
      ←coords,show (jacobian M.outputs p).mulVecLin (D.source.symm (T x))=0 from hx,map_zero] at eq
    have hz : y=0 := inj (show D.q.comp (momentDerivative a) y = D.q.comp (momentDerivative a) 0 from
      (congrArg Prod.fst eq).symm.trans (map_zero _).symm)
    have h2 : x 2=0 := by
      have e := congrArg Prod.snd eq
      rw [hz] at e
      have zero : binaryMomentPolar a 0=0 := (momentDerivative a).map_zero
      simpa [zero,ha] using e.symm
    funext i
    fin_cases i
    · exact congrFun hz 0
    · exact congrFun hz 1
    · exact h2
  refine ⟨p,?_⟩
  have sub : A.range≤(jacobian M.outputs p).mulVecLin.range := by rintro _ ⟨x,rfl⟩;exact ⟨_,rfl⟩
  simpa only [LinearMap.finrank_range_of_inj inject,finrank_fin_fun,Matrix.finrank_range_mulVecLin] using Submodule.finrank_mono sub

end DimensionGrowth.SingleLineCubicScroll
