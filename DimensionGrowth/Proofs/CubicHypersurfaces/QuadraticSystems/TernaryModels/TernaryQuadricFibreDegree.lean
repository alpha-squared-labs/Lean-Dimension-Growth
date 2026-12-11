/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryQuadricContractedLine
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.PlaneIntersection
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Finite base loci of ternary quadratic systems and the projective
fibres of a four-output map, all over the original field. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

private theorem splitHomogeneousQuadric {k : Type} [Field k] {F : Poly k 3}
    (quad : F.IsHomogeneous 2) (nz : F≠0) (red : ¬Irreducible F) :
    ∃ L M : Poly k 3,L.IsHomogeneous 1 ∧ M.IsHomogeneous 1 ∧ F=L*M := by
  have degree := quad.totalDegree nz
  have nonunit : ¬IsUnit F := fun u ↦ by have z := (isUnit_iff_totalDegree_eq_zero nz).mp u; omega
  obtain ⟨a,b,eq,ua,ub⟩ : ∃ a b,F=a*b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
    by_contra! h
    exact red ⟨nonunit,fun a b e ↦ or_iff_not_imp_left.mpr (h a b e)⟩
  have prod : a*b≠0 := eq ▸ nz
  have da : a.totalDegree≠0 := fun z ↦ ua ((isUnit_iff_totalDegree_eq_zero (left_ne_zero_of_mul prod)).mpr z)
  have db : b.totalDegree≠0 := fun z ↦ ub ((isUnit_iff_totalDegree_eq_zero (right_ne_zero_of_mul prod)).mpr z)
  have sum := totalDegree_mul_of_isDomain (left_ne_zero_of_mul prod) (right_ne_zero_of_mul prod)
  rw [← eq,degree] at sum
  obtain ⟨z,_,aff⟩ := affine_linear_of_degree_one b (by omega)
  have lin : (linForm z).IsHomogeneous 1 := (homogeneousSubmodule (Fin 3) k 1).sum_mem
    fun i _ ↦ (isHomogeneous_X k i).C_mul _
  have top := congrArg (homogeneousComponent 2) eq
  rw [homogeneousComponent_eq_self quad,aff,mul_add,map_add,component_mul_form (isHomogeneous_C _ _),
    component_mul_form lin] at top
  simp only [Nat.zero_le,ite_true,Nat.sub_zero,homogeneousComponent_eq_zero 2 a (by omega),
    zero_mul,zero_add,Nat.reduceLeDiff,Nat.reduceSub] at top
  exact ⟨_,_,homogeneousComponent_mem 1 a,lin,top⟩

private theorem properPlaneCut {k : Type} [Field k] {f g : Poly k 3} {d : ℕ}
    (hf : f.IsHomogeneous d) (irr : Irreducible f) (hg : g.IsHomogeneous 2) (proper : ¬f∣g) :
    (hypersurface f ∩ hypersurface g).Finite ∧ (hypersurface f ∩ hypersurface g).ncard≤d*2 := by
  let S := hypersurface f ∩ hypersurface g
  have bound (s : Finset (Point k 3)) (hs : ↑s ⊆ S) : s.card≤d*2 :=
    projectivePlaneIntersection_card hf irr hg proper s (fun x hx ↦ (hs hx).1) (fun x hx ↦ (hs hx).2)
  have finite : S.Finite := by
    by_contra inf
    obtain ⟨s,hs,size⟩ := Set.Infinite.exists_subset_card_eq inf (d*2+1)
    have le := bound s hs
    omega
  exact ⟨finite,(Set.ncard_eq_toFinset_card _ finite).trans_le (bound finite.toFinset (by simp))⟩

/-- The common projective zeros of a quadratic system of rank at least
two are at most four if no ground-field line divides the whole system.
The same bound holds in the presence of a repeated factor in a member. -/
theorem ternaryQuadrics_regularBase {k : Type} [Field k] (V : Submodule k (Poly k 3))
    (dim : 2≤finrank k V) (quad : ∀ g∈V,g.IsHomogeneous 2)
    (regular : ∀ L : Poly k 3, L.IsHomogeneous 1 → L≠0 → ∃ g∈V,¬L∣g) :
    let S := {p : Point k 3 | ∀ g∈V,p∈hypersurface g}
    S.Finite ∧ S.ncard≤4 := by
  classical
  intro S
  have finiteDim : Module.Finite k V :=
    Submodule.finiteDimensional_of_le (show V≤homogeneousSubmodule (Fin 3) k 2 from quad)
  have notBot : V≠⊥ := fun e ↦ by rw [e,finrank_bot] at dim; omega
  obtain ⟨F,hF,nF⟩ := Submodule.exists_mem_ne_zero_of_ne_bot notBot
  have hom := quad F hF
  by_cases irr : Irreducible F
  · have transverse : ∃ g∈V,¬F∣g := by
      by_contra! divides
      have incl : V≤k ∙ F := by
        intro g hg
        obtain ⟨b,eq⟩ := divides g hg
        by_cases zero : g=0
        · exact zero ▸ Submodule.zero_mem _
        have nb : b≠0 := right_ne_zero_of_mul (eq ▸ zero)
        have dg := (quad g hg).totalDegree zero
        rw [eq,totalDegree_mul_of_isDomain nF nb,hom.totalDegree nF] at dg
        have Cb := totalDegree_eq_zero_iff_eq_C.mp (show b.totalDegree=0 by omega)
        exact Submodule.mem_span_singleton.mpr ⟨_,by rw [smul_eq_C_mul,← Cb,mul_comm,← eq]⟩
      have small := Submodule.finrank_mono incl
      rw [finrank_span_singleton nF] at small
      omega
    obtain ⟨g,hg,proper⟩ := transverse
    have cut := properPlaneCut hom irr (quad g hg) proper
    have sub : S ⊆ hypersurface F ∩ hypersurface g := fun p hp ↦ ⟨hp F hF,hp g hg⟩
    exact ⟨cut.1.subset sub,(Set.ncard_le_ncard sub cut.1).trans cut.2⟩
  · obtain ⟨L,M,hL,hM,fac⟩ := splitHomogeneousQuadric hom nF irr
    have prod : L*M≠0 := fac ▸ nF
    have count (P : Poly k 3) (lin : P.IsHomogeneous 1) (nz : P≠0) :
        (S ∩ hypersurface P).Finite ∧ (S ∩ hypersurface P).ncard≤2 := by
      obtain ⟨g,hg,proper⟩ := regular P lin nz
      have irreducible := irreducible_of_totalDegree_eq_one (lin.totalDegree nz) (by
        intro d h
        apply isUnit_iff_ne_zero.mpr
        rintro rfl
        exact nz (MvPolynomial.ext P 0 (fun a ↦ by simpa using h a)))
      have cut := properPlaneCut lin irreducible (quad g hg) proper
      have sub : S ∩ hypersurface P ⊆ hypersurface P ∩ hypersurface g := fun p hp ↦ ⟨hp.2,hp.1 g hg⟩
      exact ⟨cut.1.subset sub,(Set.ncard_le_ncard sub cut.1).trans cut.2⟩
    have l := count L hL (left_ne_zero_of_mul prod)
    have m := count M hM (right_ne_zero_of_mul prod)
    have sub : S ⊆ (S ∩ hypersurface L) ∪ (S ∩ hypersurface M) := by
      intro p hp
      have zero : eval p.rep F=0 := hp F hF
      rw [fac,map_mul] at zero
      exact (mul_eq_zero.mp zero).imp (fun h ↦ ⟨hp,h⟩) (fun h ↦ ⟨hp,h⟩)
    have finite := l.1.union m.1
    have le := (Set.ncard_le_ncard sub finite).trans (Set.ncard_union_le _ _)
    exact ⟨finite.subset sub,by omega⟩

end DimensionGrowth
