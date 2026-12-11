/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveComponents

/-! Uniform complexity of all subsets of a zero-dimensional parameter locus. -/
public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth
set_option autoImplicit false

private theorem complexity_of_finite_card {k : Type} [Field k] {p : ℕ} {S : Set (Vec k p)}
    (finite : S.Finite) : complexity S (max (p+1) S.ncard) := by
  classical
  let D := max (p+1) S.ncard
  let coord (z : Vec k p) (i : Fin p) : Poly k p := X i - C (z i)
  let chart (z : Vec k p) : Chart k p := ⟨List.ofFn (coord z),[]⟩
  have bound (z : Vec k p) : (chart z).bounded D := by
    refine ⟨by simpa only [chart,List.length_ofFn,List.length_nil,add_zero] using (Nat.le_succ p).trans (le_max_left ..),?_⟩
    intro f hf
    obtain ⟨i,rfl⟩ := (List.mem_ofFn.mp (by simpa [chart] using hf : f ∈ List.ofFn (coord z)))
    exact (totalDegree_sub ..).trans (max_le (by simp [D]) (by simp [D]))
  have point (z x : Vec k p) : x ∈ (chart z).carrier ↔ x = z := by
    constructor
    · intro hx
      exact funext fun i ↦ sub_eq_zero.mp (by simpa [coord] using hx.1 (coord z i) (List.mem_ofFn.mpr ⟨i,rfl⟩))
    · rintro rfl
      simp [chart,Chart.carrier,coord]
  refine ⟨(Nat.le_succ p).trans (le_max_left ..),finite.toFinset.toList.map chart,?_,?_,?_⟩
  · simp [Set.ncard_eq_toFinset_card S finite]
  · intro U h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact bound z
  · ext x
    simp [point]

/-- Both the number of point strata and the complexity of every subset
are uniformly bounded as the zero-dimensional parameter set varies. -/
theorem finiteParameterSubset_bounds (b : ℕ) : ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (p : ℕ) (V S : Set (Vec k p)), complexity V b → dimAtMost V 0 → S ⊆ V →
    S.ncard ≤ D ∧ complexity S D := by
  choose C _ bounds using fun p ↦ finiteConstructible_card b p
  let cap := (Finset.range (b+1)).sup fun p ↦ ⌈C p⌉₊
  refine ⟨max (b+1) cap,fun k _ _ p V S size dim sub ↦ ?_⟩
  have fin := fourPolar_finite_of_dimZero V dim
  have h : V.ncard ≤ ⌈C p⌉₊ := Nat.cast_le.mp ((bounds p k V size fin).2.trans (Nat.le_ceil _))
  have inRange : p ∈ Finset.range (b+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le size.1)
  have count : S.ncard ≤ cap := (Set.ncard_le_ncard sub fin).trans
    (h.trans (Finset.le_sup (f:=fun p ↦ ⌈C p⌉₊) inRange))
  exact ⟨count.trans (le_max_right ..),
    (complexity_of_finite_card (fin.subset sub)).enlarge (max_le_max (Nat.succ_le_succ size.1) count)⟩

/-- The budget depends only on the format of V. No presentation of its
chosen subset S is required, and the coordinate count can vary up to b. -/
theorem finiteParameterSubset_complexity (b : ℕ) : ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (p : ℕ) (V S : Set (Vec k p)), complexity V b → dimAtMost V 0 → S ⊆ V → complexity S D := by
  obtain ⟨D,bound⟩ := finiteParameterSubset_bounds b
  exact ⟨D,fun k _ _ p V S size dim sub ↦ (bound k p V S size dim sub).2⟩

/-- Every top component of a zero-dimensional parameter set is a
singleton with its point in the original set. -/
theorem finiteParameterComponent_eq_singleton {k : Type} [Field k] {p : ℕ}
    {S C : Set (Vec k p)} (dim : affineDim S = (0 : ℕ)) (top : topComponent S C 0) :
    ∃ x ∈ S, C = {x} := by
  classical
  let fin := fourPolar_finite_of_dimZero S (Or.inr ⟨0,dim,by simp⟩)
  let J (x : Vec k p) := vanishingIdeal k ({x} : Set (Vec k p))
  have le : fin.toFinset.inf J ≤ vanishingIdeal k S := by
    intro f hf x hx
    exact (mem_vanishingIdeal_singleton_iff x f).mp (Finset.inf_le (f:=J) (fin.mem_toFinset.mpr hx) hf)
  obtain ⟨x,hx,sub⟩ := top.2.1.inf_le'.mp (le.trans (le_zeroLocus_iff_le_vanishingIdeal.mp top.2.2.2))
  have eq : J x = vanishingIdeal k C := Ideal.IsMaximal.eq_of_le (inferInstanceAs (J x).IsMaximal) top.2.1.ne_top sub
  refine ⟨x,fin.mem_toFinset.mp hx,Set.Subset.antisymm (fun y hy ↦ ?_) ?_⟩
  · apply Set.mem_singleton_iff.mpr
    funext j
    have h := (sub ((mem_vanishingIdeal_singleton_iff x (X j - MvPolynomial.C (x j))).mpr (by simp))) y hy
    simpa only [map_sub,aeval_X,aeval_C,Algebra.algebraMap_self,RingHom.id_apply,sub_eq_zero] using h
  · rw [← top.1,← eq]
    exact zeroLocus_vanishingIdeal_le _

end DimensionGrowth
