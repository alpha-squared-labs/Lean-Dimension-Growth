/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointSegreFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointStrata

/-! The nonzero-centre geometric input of `Claim.lineAndIsolatedPoints` on the actual two endpoint
opens. The control of the three-dimensional fibres uses `Claim.fourNormalRows`. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.LinePoint

/-- Above nonzero centre output the retained incidence has dimension at
most three. The original displacement and the untwisted frequency together
pay at least f−1 conditions for a three-dimensional retained fibre. -/
theorem retainedNonzeroCentre_of_small (rows : Claim.fourNormalRows) {k : Type} [Field k] [IsAlgClosed k]
    [NeZero (2:k)] {f : ℕ} (M : NormalForms k 4 f) (levels : ∀ y≠0,affineDim (M.fiber y)≤1)
    (gen : M.genericallyFinite) (O : Set (Vec k 4)) :
    let S := fun (p : Vec k 4) (v : Vec k f) ↦
      {z∈nonzeroCentreEndpointFiber M p v | front z∈O ∧ front z+p∈O}
    (∀ p v,dimAtMost (S p v) 3) ∧
    codimAtLeast {z : Vec k (4+f) | affineDim (S (front z) (back z))=3} (f-1) := by
  intro S
  have bound := quaternaryNonzeroCentre_dimension M levels
  have wide := (rows k f M gen levels).2.2 (exceptionalOutputCone_preimage M gen)
  have sub (p v) : S p v⊆nonzeroCentreEndpointFiber M p v := fun _ h ↦ h.1
  refine ⟨fun p v ↦ dimAtMost_subset (sub p v) (bound p v),?_⟩
  have incl : {z : Vec k (4+f) | affineDim (S (front z) (back z))=3}⊆
      {z | affineDim (nonzeroCentreEndpointFiber M (front z) (back z))=3} := by
    intro z hz
    have eq : affineDim (S (front z) (back z))=3 := hz
    have lo := affineDim_mono (sub (front z) (back z))
    rw [eq] at lo
    exact (affineDim_le_of_dimAtMost (bound _ _)).antisymm lo
  rcases wide with empty|⟨le,dim⟩
  · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ incl))
  · exact Or.inr ⟨le,(affineDim_mono incl).trans dim⟩

/-- The Segre projection supplies the nonzero-fibre bound at five or more outputs. -/
theorem retainedNonzeroCentre (rows : Claim.fourNormalRows) {k : Type} [Field k] [IsAlgClosed k]
    [NeZero (2:k)] {f : ℕ} (many : 5≤f) (M : NormalForms k 4 f) (shape : lineAndPoints M.base)
    (gen : M.genericallyFinite) (O : Set (Vec k 4)) :
    let S := fun (p : Vec k 4) (v : Vec k f) ↦
      {z∈nonzeroCentreEndpointFiber M p v | front z∈O ∧ front z+p∈O}
    (∀ p v,dimAtMost (S p v) 3) ∧
    codimAtLeast {z : Vec k (4+f) | affineDim (S (front z) (back z))=3} (f-1) := 
  retainedNonzeroCentre_of_small rows M (smallFibres M many shape) gen O

end DimensionGrowth.LinePoint
