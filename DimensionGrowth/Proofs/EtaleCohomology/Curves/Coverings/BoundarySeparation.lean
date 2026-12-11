/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.CurveLinearSections
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.BoundaryProjectionHeights
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.DescentHeight
public import Mathlib.LinearAlgebra.CrossProduct

/-! Separation of the geometric points at infinity in the strong coefficient-height cutoff. For two
distinct points the determinant of their projected pairs is the equation
of their joining line evaluated at the centre. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

/-- Projective directions supported on the boundary X₀=0. -/
def spaceCurveBoundary {k : Type*} [Field k] (I : Ideal (Poly k 4)) : Set (Point k 3) :=
  {q | Fin.cons 0 q.rep ∈ zeroLocus k I}

theorem spaceCurveBoundary_card {k : Type*} [Field k] {e : ℕ} (I : Ideal (Poly k 4))
    (hi : IsProjectiveIdeal I) (degree : DimDegree I 1 e) (affine : X 0 ∉ I) :
    (spaceCurveBoundary I).Finite ∧ (spaceCurveBoundary I).ncard ≤ e := by
  let z (q : Point k 3) : Vec k 4 := Fin.cons 0 q.rep
  have nonzero (q) : z q ≠ 0 := fun h ↦ q.rep_ne_zero (funext fun i ↦ congrFun h i.succ)
  let put (q : Point k 3) := Projectivization.mk k (z q) (nonzero q)
  have inj : Function.Injective put := by
    intro p q eq
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' k ..).mp eq
    exact p.mk_rep.symm.trans (((Projectivization.mk_eq_mk_iff' k ..).mpr
      ⟨a,funext fun i ↦ congrFun ha i.succ⟩).trans q.mk_rep)
  obtain ⟨finite,bound⟩ := curve_proper_linear_cut I hi degree (X 0) (isHomogeneous_X k _) affine
  have on : Set.MapsTo put (spaceCurveBoundary I) (idealPoints I ∩ hypersurface (X 0)) := by
    intro p hp
    obtain ⟨a,scale⟩ := Projectivization.exists_smul_eq_mk_rep k (z p) (nonzero p)
    have rep : (put p).rep = (a:k) • z p := scale.symm
    refine ⟨show (put p).rep ∈ zeroLocus k I by
      rw [rep]; exact homogeneous_zeroLocus_smul I hi.1 hp _,?_⟩
    change eval (put p).rep (X 0) = 0
    simp [rep,z]
  exact ⟨(finite.preimage inj.injOn).subset on,(Set.ncard_le_ncard_of_injOn put on inj.injOn finite).trans bound⟩

/-- A nonzero affine linear equation excludes at most one grid side
many nodes, also over a finite field when the grid embeds in it. -/
theorem boundaryLine_gridExceptions {k : Type*} [Field k] (c : Vec k 3) (nz : c ≠ 0)
    (T : Finset ℤ) (distinct : Set.InjOn (fun i : ℤ ↦ (i:k)) T) :
    ∃ bad : Finset (ℤ × ℤ), bad.card ≤ T.card ∧ ∀ u ∈ T ×ˢ T, u ∉ bad →
      c 0*(u.1:k)+c 1*(u.2:k)+c 2 ≠ 0 := by
  let bad := (T ×ˢ T).filter fun u ↦ c 0*(u.1:k)+c 1*(u.2:k)+c 2 = 0
  have grid (u) (hu : u ∈ bad) := Finset.mem_product.mp (Finset.mem_filter.mp hu).1
  have zero (u) (hu : u ∈ bad) := (Finset.mem_filter.mp hu).2
  refine ⟨bad,?_,fun u hu h eq ↦ h (Finset.mem_filter.mpr ⟨hu,eq⟩)⟩
  by_cases first : c 0 = 0
  · by_cases second : c 1 = 0
    · have third : c 2 ≠ 0 := fun h ↦ nz (funext fun i ↦ by fin_cases i <;> assumption)
      have empty : bad = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun u hu ↦ third (by simpa [first,second] using zero u hu))
      simp [empty]
    · apply Finset.card_le_card_of_injOn Prod.fst (fun u hu ↦ (grid u hu).1)
      intro u hu v hv h
      apply Prod.ext h
      apply distinct (grid u hu).2 (grid v hv).2
      apply mul_left_cancel₀ second
      have eq := (zero u hu).trans (zero v hv).symm
      simpa [first] using eq
  · apply Finset.card_le_card_of_injOn Prod.snd (fun u hu ↦ (grid u hu).2)
    intro u hu v hv h
    apply Prod.ext _ h
    apply distinct (grid u hu).1 (grid v hv).1
    apply mul_left_cancel₀ first
    have eq := (zero u hu).trans (zero v hv).symm
    simpa only [show u.2 = v.2 from h,add_left_inj] using eq

theorem projectedBoundaryPair_det {k : Type} [Field k] (u : ℤ × ℤ) (v w : Vec k 3) :
    (projectedBoundaryPair u v) 0*(projectedBoundaryPair u w) 1 -
      (projectedBoundaryPair u v) 1*(projectedBoundaryPair u w) 0 =
      (v ⨯₃ w) 0*(u.1:k)+(v ⨯₃ w) 1*(u.2:k)+(v ⨯₃ w) 2 := by
  simp [projectedBoundaryPair,cross_apply]
  ring

/-- Every pair in the same finite set is separated by each surviving
projection. Multiplicity at a single boundary point causes no exclusion. -/
theorem boundarySeparation_gridExceptions {k : Type} [Field k] (S : Finset (Point k 3))
    (T : Finset ℤ) (distinct : Set.InjOn (fun i : ℤ ↦ (i:k)) T) :
    ∃ bad : Finset (ℤ × ℤ), bad.card ≤ S.card^2*T.card ∧ ∀ u ∈ T ×ˢ T, u ∉ bad →
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        (projectedBoundaryPair u p.rep) 0*(projectedBoundaryPair u q.rep) 1 ≠
        (projectedBoundaryPair u p.rep) 1*(projectedBoundaryPair u q.rep) 0 := by
  let pairs := (S ×ˢ S).filter (fun t ↦ t.1 ≠ t.2)
  have nonzero (t : pairs) : t.val.1.rep ⨯₃ t.val.2.rep ≠ 0 :=
    crossProduct_ne_zero_iff_linearIndependent.mpr (Projectivization.linearIndependent_pair_iff_ne.mpr
      (Finset.mem_filter.mp t.property).2)
  choose bad cost avoid using fun t : pairs ↦ boundaryLine_gridExceptions _ (nonzero t) T distinct
  let allBad := Finset.univ.biUnion bad
  refine ⟨allBad,?_,?_⟩
  · calc
      _ ≤ ∑ t : pairs, (bad t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t : pairs, T.card := Finset.sum_le_sum fun t _ ↦ cost t
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Finset.card_filter_le ..).trans_eq (by simp [sq]))
  · intro u hu good p hp q hq ne
    let t : pairs := ⟨(p,q),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,ne⟩⟩
    rw [← sub_ne_zero,projectedBoundaryPair_det]
    exact avoid t u hu (fun mem ↦ good (Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,mem⟩))

end DimensionGrowth
