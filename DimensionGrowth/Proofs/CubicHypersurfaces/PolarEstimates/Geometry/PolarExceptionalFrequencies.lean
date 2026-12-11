/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarMarkedConormals
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection

/-! Frequencies with positive-dimensional projective contact. Every such
frequency hyperplane meets the finite projective singular locus. For each
of its points the incidence with the smooth conormal has dimension at
most n-1, and the cone fibre over the frequency has dimension at least
two. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}

/-- Choose finitely many representatives of all projective singular
points of the pair. Every representative belongs to the original affine
singular cone. -/
theorem polarPair_finiteSingularDirections {Q F : Poly k n} (q : Q.IsHomogeneous 2)
    (f : F.IsHomogeneous 3) (sing : dimAtMost (singularCI ![Q,F]) 1) :
    ∃ T : Finset (Vec k n), (∀ z∈T,z∈singularCI ![Q,F] ∧ z≠0) ∧
      ∀ x∈singularCI ![Q,F], x≠0 → ∃ z∈T, ∃ a : k, a≠0 ∧ z=a • x := by
  classical
  let U (i : Fin n) := {x∈singularCI ![Q,F] | x i=1}
  have finite : (⋃ i,U i).Finite := Set.finite_iUnion fun i ↦
    finiteChart_of_dimAtMost_one _ sing (polarPair_singular_smul q f) i
  refine ⟨finite.toFinset,?_,?_⟩
  · intro z hz
    obtain ⟨i,mem⟩ := Set.mem_iUnion.mp (finite.mem_toFinset.mp hz)
    exact ⟨mem.1,fun eq ↦ zero_ne_one ((congrFun eq i).symm.trans mem.2)⟩
  · intro x hx nx
    obtain ⟨i,pivot⟩ := Function.ne_iff.mp nx
    change x i≠0 at pivot
    let a := (x i)⁻¹
    exact ⟨a • x,finite.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i,polarPair_singular_smul q f a x hx,
      inv_mul_cancel₀ pivot⟩),a,inv_ne_zero pivot,rfl⟩

/-- The codimension-three exceptional frequency bound, from the separate
bound for the common polar locus of each original nonzero singular point.
The zero frequency is included. -/
theorem polarFrequency_codimThree_of_fixedTangent {Q F : Poly k n} (q : Q.IsHomogeneous 2)
    (f : F.IsHomogeneous 3) (width : 3≤n) (baseDim : dimAtMost {x | eval x Q=0 ∧ eval x F=0} (n-2:ℕ))
    (sing : dimAtMost (singularCI ![Q,F]) 1)
    (fixed : ∀ z∈singularCI ![Q,F], z≠0 → dimAtMost
      {x | eval x Q=0 ∧ eval x F=0 ∧ eval x (polar Q z)=0 ∧ eval x (polar F z)=0} (n-3:ℕ)) :
    codimAtLeast (polarFrequencyJump Q F 1) 3 := by
  classical
  obtain ⟨T,points,cover⟩ := polarPair_finiteSingularDirections q f sing
  let idx := (Fintype.equivFin ↥T).symm
  let W (i : Fin (Fintype.card ↥T)) := {v : Vec k n | eval (idx i).val (linForm v)=0 ∧
    ¬dimAtMost (polarFrequencySingular Q F v) 1}
  have thin (i) : dimAtMost (W i) (n-3:ℕ) :=
    polarMarkedConormal_largeFibres Q F _ width baseDim sing
      (fixed _ (points _ (idx i).property).1 (points _ (idx i).property).2)
  have origin := dimAtMost_of_affineDim_le (d:=n-3) ({0} : Set (Vec k n))
    ((affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.finite_singleton _))).trans (by simp))
  refine Or.inr ⟨width,affineDim_le_of_dimAtMost (dimAtMost_subset (T:=({0} : Set (Vec k n)) ∪ ⋃ i,W i) ?_
    (dimAtMost_union origin (dimAtMost_iUnion_fin W thin)))⟩
  intro v hv
  by_cases nv : v=0
  · exact Or.inl nv
  have big : ¬dimAtMost (polarFrequencySingular Q F v) 1 := hv.resolve_left nv
  obtain ⟨x,_,nx,on,cut⟩ := polarSection_contact_meets_singular q f v nv ∅ (by simp) (by
    simpa [polarFrequencySingular] using big)
  obtain ⟨z,hz,a,_,eq⟩ := cover x on nx
  obtain ⟨i,rep⟩ := idx.surjective (⟨z,hz⟩ : ↥T)
  refine Or.inr (Set.mem_iUnion.mpr ⟨i,?_,big⟩)
  rw [rep]
  change eval z (linForm v)=0
  have lin : (linForm v).IsHomogeneous 1 := IsHomogeneous.sum _ _ 1 fun j _ ↦ isHomogeneous_C_mul_X _ j
  rw [eq,lin.eval_smul,cut,mul_zero]

end DimensionGrowth
