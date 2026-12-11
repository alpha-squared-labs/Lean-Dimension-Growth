/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointDisplacementRankBounds
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointComponentGauss

/-! The four retained the polar pencil estimates in singular codimension four rows over the geometric residue
field. Each row carries both dimension bounds, its displacement
support and the nonvanishing required by its slice. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

/-- Affine cone dimensions for the midpoint closure and its section
at infinity. Only the second and third rows require a nonzero
coefficient at the displacement. -/
def fourPolarSliceGeometry {k : Type} [Field k] {n : ℕ} (F : Poly k n) (b : ℕ)
    (h : Vec k n) (i : Fin 4) : Prop :=
  dimAtMost (singularCI (midpoint F h)) (b+i.val+1:ℕ) ∧
    dimAtMost (polarInfinity F h) (b+min (i.val+1) 3:ℕ) ∧
    ((i.val=1 ∨ i.val=2) → eval h F≠0 ∨ gradientAt F h≠0)

/-- Every displacement of Hessian rank at least two belongs to a
row for which the slice hypotheses hold. Each support is counted
by its geometric displacement locus, by T in row three, or by the
rank-two cubic displacements in row four. Indices start at zero. -/
theorem fourPolar_selectSliceGeometry {k : Type} [Field k] [IsAlgClosed k]
    [NeZero (2:k)] [NeZero (3:k)] {n b : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    (ambient : n=b+6) (size : dimAtMost (singularCone F) (b+1:ℕ)) (h : Vec k n)
    (rank : 2≤(hessian F h).rank) :
    ∃ i : Fin 4, fourPolarSliceGeometry F b h i ∧
      (h∈fourPolarGeometricSets F b i ∨ (i.val=2 ∧ h∈exceptionalT F b) ∨
        (i.val=3 ∧ eval h F=0 ∧ (hessian F h).rank=2)) := by
  let X := singularCI (midpoint F h)
  let Z := polarInfinity F h
  have low : dimAtMost Z (b+3:ℕ) ∧ dimAtMost X (b+4:ℕ) ∧
      (↑(b+4)≤affineDim X → h∈fourPolarGeometricSets F b 3 ∨ (eval h F=0 ∧ (hessian F h).rank=2)) :=
    midpointSingular_rankTwoRows hom ambient size h rank
  have last : fourPolarSliceGeometry F b h 3 :=
    ⟨low.2.1,low.1,fun impossible ↦ ((by decide : ¬(3=1 ∨ 3=2)) impossible).elim⟩
  have first := midpointSingular_geometricRows hom size h
  by_cases small : dimAtMost X (b+1:ℕ) ∧ dimAtMost Z (b+1:ℕ)
  · exact ⟨0,⟨small.1,small.2,fun impossible ↦ ((by decide : ¬(0=1 ∨ 0=2)) impossible).elim⟩,
      Or.inl (Set.mem_univ h)⟩
  by_cases regular : eval h F≠0 ∨ gradientAt F h≠0
  · by_cases second : dimAtMost X (b+2:ℕ) ∧ dimAtMost Z (b+2:ℕ)
    · refine ⟨1,⟨second.1,second.2,fun _ ↦ regular⟩,Or.inl ?_⟩
      rcases not_and_or.mp small with x | z
      · exact first.1 (affineDim_ge_succ_of_not_dimAtMost _ x)
      · exact Or.inr (affineDim_ge_succ_of_not_dimAtMost _ z)
    by_cases third : dimAtMost X (b+3:ℕ)
    · refine ⟨2,⟨third,low.1,fun _ ↦ regular⟩,?_⟩
      rcases not_and_or.mp second with x | z
      · rcases first.2 (affineDim_ge_succ_of_not_dimAtMost _ x) with inside | exc
        · exact Or.inl inside
        · exact Or.inr (Or.inl ⟨rfl,exc⟩)
      · exact Or.inl (affineDim_ge_succ_of_not_dimAtMost _ z)
    · rcases low.2.2 (affineDim_ge_succ_of_not_dimAtMost _ third) with inside | two
      · exact ⟨3,last,Or.inl inside⟩
      · exact ⟨3,last,Or.inr (Or.inr ⟨rfl,two⟩)⟩
  · push Not at regular
    exact ⟨3,last,Or.inl ⟨regular.1,fun i ↦ congrFun regular.2 i⟩⟩

end DimensionGrowth
