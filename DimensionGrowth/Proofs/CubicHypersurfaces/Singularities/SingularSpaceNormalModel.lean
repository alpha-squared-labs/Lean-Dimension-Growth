/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoPencilModel
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import Mathlib.Algebra.MvPolynomial.Funext

/-! The normal quadrics of a cubic singular along a linear space.
The presentation is built in the original coordinates, with any
vertex directions retained. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n t f : ℕ}

/-- A linear presentation bounds the number of independent first partials,
even when its target has no chosen coordinates. -/
theorem effective_le_presentation {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {F : Poly k n} {g : V → k} (presentation : presents F g) :
    effective F ≤ finrank k V := by
  obtain ⟨L,onto,values⟩ := presentation
  let P := Fintype.linearCombination k fun i ↦ pderiv i F
  have sub : L.ker ≤ P.ker := by
    intro v hv
    change polar F v = 0
    apply MvPolynomial.funext
    intro x
    obtain ⟨p,ev,slope⟩ := affineLine_polar_evaluation F x v
    have fixed : p = Polynomial.C (eval x F) := by
      apply Polynomial.funext
      intro a
      rw [ev,values,values x,map_add,map_smul,LinearMap.mem_ker.mp hv,smul_zero,add_zero,
        Polynomial.eval_C]
    simpa [fixed] using (slope 0).symm
  have ranks := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun] at ranks
  have kernel := Submodule.finrank_mono sub
  have total : effective F + finrank k P.ker = n := (vertex_kernel_rank F).2
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left kernel (effective F)).trans_eq
    (total.trans ranks.symm))

/-- If a cubic is singular on a vector space of codimension `t`, its
equation has the form `sum aᵢ Qᵢ(z) + C(z)`. The chosen quadratic
outputs are independent and the map to the displayed coordinates is
surjective. This works over the field defining the linear space. -/
theorem singularSpace_normalFrame {F : Poly k n} (hom : F.IsHomogeneous 3)
    (S : Submodule k (Vec k n)) (width : finrank k S+t=n)
    (sing : (S : Set _) ⊆ singularCone F) :
    ∃ f, ∃ M : NormalForms k t f, ∃ L : Vec k n →ₗ[k] (Vec k f × Vec k t),
      Function.Surjective L ∧ (∀ x, eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual) ∧
      ∀ x, (L x).2=0 ↔ x∈S := by
  classical
  obtain ⟨W,comp⟩ := S.exists_isCompl
  let split := S.prodEquivOfIsCompl W comp
  have dim : finrank k W=t := by
    have total := split.finrank_eq
    rw [Module.finrank_prod,finrank_fin_fun] at total
    omega
  let normal := (finBasisOfFinrankEq k W dim).equivFun
  let N := W.subtype.comp normal.symm.toLinearMap
  let P := Fintype.linearCombination k fun i ↦ pderiv i F
  let D := (linearPullback N).toLinearMap.comp (P.comp S.subtype)
  let b := finBasis k D.range
  let coord := b.equivFun.toLinearMap.comp D.rangeRestrict
  let out (i : Fin (finrank k D.range)) : Poly k t := (b i).val
  have quadric (i) : (out i).IsHomogeneous 2 := by
    obtain ⟨v,eq⟩ := (b i).property
    rw [show out i=D v from eq.symm]
    exact homogeneous_linearPullback N (cubicPolar_homogeneous hom v.val)
  let M : NormalForms k t (finrank k D.range) :=
    ⟨out,quadric,b.linearIndependent.map' D.range.subtype (Submodule.ker_subtype _),
      linearPullback N F,homogeneous_linearPullback N hom⟩
  let L := (coord.prodMap normal.toLinearMap).comp split.symm.toLinearMap
  refine ⟨_,M,L,?_,?_,?_⟩
  · rintro ⟨a,z⟩
    obtain ⟨u,hu⟩ := D.surjective_rangeRestrict (b.equivFun.symm a)
    refine ⟨split (u,normal.symm z),?_⟩
    change Prod.map coord normal (split.symm (split _)) = _
    rw [split.symm_apply_apply]
    exact Prod.ext (by change b.equivFun (D.rangeRestrict u)=a; rw [hu,b.equivFun.apply_symm_apply])
      (normal.apply_symm_apply z)
  · intro x
    obtain ⟨⟨s,w⟩,rfl⟩ := split.surjective x
    have expand : ∑ i, coord s i • out i = D s := by
      calc
        _ = D.range.subtype (∑ i, b.repr (D.rangeRestrict s) i • b i) := by
          rw [map_sum]; simp only [map_smul]; rfl
        _ = _ := by rw [b.sum_repr]; rfl
    have pair : dot (coord s) (M.mapValue (normal w)) = eval w.val (polar F s.val) := by
      calc
        _ = eval (normal w) (∑ i, coord s i • out i) := by
          simp [dot,NormalForms.mapValue,M,smul_eq_C_mul]
        _ = eval (N (normal w)) (polar F s.val) := by rw [expand]; exact eval_linearPullback ..
        _ = _ := by simp [N]
    have vanish := sing s.property
    have zero : eval s.val (polar F w.val)=0 := by simp [polar,smul_eq_C_mul,vanish.2]
    change eval (s.val+w.val) F =
      dot (L (split (s,w))).1 (M.mapValue (L (split (s,w))).2) +
        eval (L (split (s,w))).2 (linearPullback N F)
    have coords : L (split (s,w))=(coord s,normal w) := by
      change Prod.map coord normal (split.symm (split _))=_
      rw [split.symm_apply_apply]; rfl
    rw [coords,cubic_add_polars hom,vanish.1,zero,pair,eval_linearPullback]
    simp [N,add_comm]
  · intro x
    change normal (split.symm x).2=0 ↔ x∈S
    rw [normal.map_eq_zero_iff]
    exact Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero S W comp

/-- The independent normal quadrics give an effective presentation over
the field of definition of the singular space. -/
theorem singularSpace_normalModel {F : Poly k n} (hom : F.IsHomogeneous 3)
    (S : Submodule k (Vec k n)) (width : finrank k S+t=n)
    (sing : (S : Set _) ⊆ singularCone F) :
    ∃ f, ∃ M : NormalForms k t f, M.hasModel F ∧ effective F ≤ f+t := by
  obtain ⟨f,M,L,onto,values,_⟩ := singularSpace_normalFrame hom S width sing
  have model : M.hasModel F := ⟨L,onto,values⟩
  exact ⟨f,M,model,by simpa only [Module.finrank_prod,finrank_fin_fun] using effective_le_presentation model⟩

end DimensionGrowth
