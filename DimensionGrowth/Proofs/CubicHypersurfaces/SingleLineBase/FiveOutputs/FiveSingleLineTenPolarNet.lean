/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import Mathlib.GroupTheory.CosetCover

/-! Projecting a three-dimensional linear system of quadrics from a low-rank
member. If some member has rank at least five, its rank-at-most-two locus
is contained in at most seven ground-field pencils. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem rank_add_smul_le {k : Type} [Field k] {n : ℕ} (A B : Mat k n) (t : k) :
    (A+t • B).rank≤A.rank+B.rank := by
  by_cases z : t=0
  · simp [z]
  have bound := (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin (t • B).mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank ..)
  rwa [←Matrix.mulVecLin_add,Matrix.finrank_range_mulVecLin,Matrix.finrank_range_mulVecLin,
    Matrix.finrank_range_mulVecLin,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero z)] at bound

/-- All projective directions of rank at most two in a net containing a
rank-five member lie in a bounded number of pencils over the input field. -/
theorem rankFiveNet_lowPencils {k : Type} [Field k] [Infinite k] {n : ℕ}
    (W : Submodule k (Poly k n)) (dim : finrank k W=3) (hom : ∀ Q∈W,Q.IsHomogeneous 2)
    (high : ∃ P∈W,5≤effective P) :
    ∃ E : Finset (Submodule k W), E.card≤7 ∧ (∀ U∈E,finrank k U≤2) ∧
      ∀ Z : W, effective Z.val≤2 → ∃ U∈E,Z∈U := by
  classical
  let : Module.Finite k W := Module.finite_of_finrank_pos (by omega)
  by_cases anchor : ∃ A : W,A≠0 ∧ effective A.val≤2
  · obtain ⟨A,na,lowA⟩ := anchor
    obtain ⟨P,hP,highP⟩ := high
    let p : W := ⟨P,hP⟩
    have outside : p∉ k ∙ A := by
      rintro mem
      obtain ⟨t,eq⟩ := Submodule.mem_span_singleton.mp mem
      have same : t • A.val=P := congrArg Subtype.val eq
      have rk := rank_add_smul_le (0: Mat k n) (quadricHessian k n A.val) t
      rw [zero_add,Matrix.rank_zero,zero_add,←map_smul,same,quadricHessian_rank_effective (hom _ hP),
        quadricHessian_rank_effective (hom _ A.property)] at rk
      omega
    let V := (k ∙ A) ⊔ (k ∙ p)
    have vd : finrank k V=2 := (Submodule.finrank_sup_span_singleton outside).trans (by rw [finrank_span_singleton na])
    have proper : V≠⊤ := fun e ↦ by rw [e,finrank_top,dim] at vd;omega
    obtain ⟨q,hq⟩ := SetLike.exists_notMem_of_ne_top V proper
    have full : V ⊔ (k ∙ q)=⊤ := Submodule.eq_top_of_finrank_eq
      ((Submodule.finrank_sup_span_singleton hq).trans (by rw [vd,dim]))
    obtain ⟨T,card,_,minor⟩ := polarPencil_minorQuadrics P q.val (hom _ hP) (hom _ q.property) highP
    let lift (e : Poly k n) : W := if he : e∈W then ⟨e,he⟩ else 0
    let pencil (e : Poly k n) : Submodule k W := (k ∙ A) ⊔ (k ∙ (lift e))
    let E := (insert 0 T).image pencil
    have size (e : Poly k n) : finrank k (pencil e)≤2 :=
      (Submodule.finrank_add_le_finrank_add_finrank ..).trans (by
        rw [finrank_span_singleton na]
        by_cases z : lift e=0
        · rw [z,Submodule.span_zero_singleton,finrank_bot];decide
        · rw [finrank_span_singleton z])
    refine ⟨E,(Finset.card_image_le.trans (Finset.card_insert_le ..)).trans (by omega),?_,?_⟩
    · rintro U hu
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hu
      exact size e
    intro Z lowZ
    obtain ⟨v,hv,z,hz,eq⟩ := Submodule.mem_sup.mp (show Z∈V ⊔ k ∙ q from full ▸ Submodule.mem_top)
    obtain ⟨a,ha,b,hb,eqv⟩ := Submodule.mem_sup.mp hv
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hb
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hz
    let y : W := s • p+t • q
    have sum : Z=r • A+y := by rw [←eq,←eqv,add_assoc]
    by_cases zero : y=0
    · refine ⟨pencil 0,Finset.mem_image_of_mem _ (Finset.mem_insert_self ..),?_⟩
      rw [sum,zero,add_zero]
      exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    have val : y.val=Z.val+(-r) • A.val := by
      rw [sum];change y.val=(r • A.val+y.val)+(-r) • A.val
      rw [neg_smul];abel
    have low : effective y.val≤4 := by
      have rk := rank_add_smul_le (quadricHessian k n Z.val) (quadricHessian k n A.val) (-r)
      rw [←map_smul,←map_add,←val,quadricHessian_rank_effective (hom _ y.property),
        quadricHessian_rank_effective (hom _ Z.property),quadricHessian_rank_effective (hom _ A.property)] at rk
      omega
    have mem : y.val∈Submodule.span k ({P,q.val} : Set _) := Submodule.mem_span_pair.mpr ⟨s,t,rfl⟩
    obtain ⟨e,he,c,nc,ey⟩ := (minor _ mem (fun h ↦ zero (Subtype.ext h))).resolve_left (by omega)
    have ew : e∈W := by
      have h := W.smul_mem c⁻¹ y.property
      rwa [ey,smul_smul,inv_mul_cancel₀ nc,one_smul] at h
    have es : y=c • lift e := Subtype.ext (by simpa [lift,ew] using ey)
    refine ⟨pencil e,Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem he),?_⟩
    rw [sum,es]
    exact Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · refine ⟨{⊥},by simp,by simp,?_⟩
    intro Z low
    have z : Z=0 := by_contra fun nz ↦ anchor ⟨Z,nz,low⟩
    exact ⟨⊥,Finset.mem_singleton_self _,by simp [z]⟩

end DimensionGrowth
