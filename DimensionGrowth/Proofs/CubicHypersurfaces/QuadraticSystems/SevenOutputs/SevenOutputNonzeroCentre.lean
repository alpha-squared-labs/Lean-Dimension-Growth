/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineQuotientFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.NonzeroCentreLevels

/-! With seven independent outputs the system of quadrics through the
given line is complete. Every nonzero output level consists of at most
two opposite points. Therefore the nonzero-centre part of the paired
incidence has geometric dimension at most two for every parameter. -/
public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth

/-- The full base-line system over a field with at least three elements
is linearly equivalent to the seven standard quadratic monomials. -/
theorem sevenOutput_baseLine_coordinates {k : Type} [Field k] (grid : Finset k) (size : 2<grid.card)
    (M : NormalForms k 4 7) (line : singleLine M.base) :
    ∃ (e : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 ≃ₗ[k] Vec k 7), ∀ x,
      M.mapValue (e x)=A (baseLineQuadraticValue x) := by
  obtain ⟨U,two,base⟩ := line
  obtain ⟨e,A,onto,_,_,eq⟩ := quaternary_baseLine_quotient_of_grid grid size M U two base.ge
  exact ⟨e,LinearEquiv.ofBijective A ⟨A.injective_iff_surjective.mpr onto,onto⟩,eq⟩

/-- No positive-dimensional nonzero fibre occurs, even over the
algebraic closure. In odd characteristic a nonempty such fibre is
exactly one sign orbit. -/
theorem sevenOutput_nonzeroFibre_sign {k : Type} [Field k] (grid : Finset k) (size : 2<grid.card)
    (M : NormalForms k 4 7) (line : singleLine M.base) (y : Vec k 7) (ny : y≠0)
    (x : Vec k 4) (hx : x∈M.fiber y) : M.fiber y={x,-x} := by
  obtain ⟨e,A,eq⟩ := sevenOutput_baseLine_coordinates grid size M line
  obtain ⟨p,rfl⟩ := e.surjective x
  have level : M.mapValue (e p)=y := hx
  have nonzero : baseLineQuadraticValue p≠0 := fun h ↦ ny (level.symm.trans ((eq p).trans (h ▸ A.map_zero)))
  have outside : p 0≠0 ∨ p 1≠0 := by
    by_contra! zero
    exact nonzero ((baseLineQuadraticValue_zero p).mpr zero)
  ext z
  obtain ⟨w,rfl⟩ := e.surjective z
  change M.mapValue (e w)=y ↔ e w∈({e p,-e p} : Set _)
  rw [←level,eq,eq,A.injective.eq_iff,baseLineQuadraticValue_eq_iff p w outside]
  change w=p ∨ w= -p ↔ e w=e p ∨ e w= -(e p)
  rw [←show e (-p)= -(e p) from e.map_neg p,e.injective.eq_iff,e.injective.eq_iff]

theorem sevenOutput_nonzeroCentre_dimension {k : Type} [Field k] [IsAlgClosed k] (M : NormalForms k 4 7)
    (line : singleLine M.base) (p : Vec k 4) (v : Vec k 7) :
    dimAtMost (nonzeroCentreEndpointFiber M p v) 2 := by
  apply nonzeroCentre_dimension_of_levels M 0 _ p v
  intro y ny
  rcases (M.fiber y).eq_empty_or_nonempty with empty | ⟨x,hx⟩
  · exact Or.inl empty
  let grid := (Finset.range 3).map (Infinite.natEmbedding k)
  rw [sevenOutput_nonzeroFibre_sign grid (by simp [grid]) M line y ny x hx]
  exact dimAtMost_zero_of_finite (Set.toFinite _)

end DimensionGrowth
