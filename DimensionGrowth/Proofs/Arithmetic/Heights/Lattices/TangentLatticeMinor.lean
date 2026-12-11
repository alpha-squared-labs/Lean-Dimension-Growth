/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.BoundaryFrameCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import Mathlib.Logic.Equiv.Fintype

/-! A frame of the full local tangent lattice reduces onto the tangent
plane. Reordering its columns puts a unit minor in the first two columns.
This permutation precedes the choice of the global projection grid. -/

public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth

theorem tangentLattice_reductionRank {R k : Type*} [CommRing R] [Field k]
    (red : R →+* k) (sur : Function.Surjective red) (A : Matrix (Fin 3) (Fin 3) R)
    (l : Vec k 3) (smooth : l ≠ 0)
    (basis : Set.range A.mulVec = {z | l ⬝ᵥ (red ∘ z) = 0}) :
    (A.map red).rank = 2 := by
  let T := LinearMap.ker (dotProductEquiv k (Fin 3) l)
  have image : (A.map red).mulVecLin.range = T := by
    ext y
    constructor
    · rintro ⟨w,rfl⟩
      choose v hv using fun i ↦ sur (w i)
      have lifts : red ∘ v = w := funext hv
      have tangent : A *ᵥ v ∈ Set.range A.mulVec := Set.mem_range_self v
      rw [basis] at tangent
      have eq : red ∘ (A *ᵥ v) = A.map red *ᵥ w := lifts ▸ funext (red.map_mulVec A v)
      change l ⬝ᵥ (A.map red *ᵥ w) = 0
      rw [← eq]; exact tangent
    · intro h
      choose v hv using fun i ↦ sur (y i)
      have lifts : red ∘ v = y := funext hv
      obtain ⟨w,hw⟩ : v ∈ Set.range A.mulVec := by
        rw [basis]; change l ⬝ᵥ (red ∘ v) = 0; rw [lifts]; exact h
      exact ⟨red ∘ w,(funext (red.map_mulVec A w)).symm.trans ((congrArg (red ∘ ·) hw).trans lifts)⟩
  have rk := Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv k (Fin 3)).map_ne_zero_iff.mpr smooth)
  rw [finrank_fin_fun] at rk
  rw [← finrank_range_mulVecLin,image]
  change finrank k T+1 = 3 at rk
  omega

theorem tangentLattice_unitMinor {R k : Type*} [CommRing R] [Field k] (red : R →+* k)
    (A : Matrix (Fin 3) (Fin 3) R) (rank : 2 ≤ (A.map red).rank) :
    ∃ (σ : Equiv.Perm (Fin 3)) (i j : Fin 3), red (boundaryFrame (A.submatrix id σ) i j).det ≠ 0 := by
  let M := A.map red
  obtain ⟨κ,c,hc,span,ind⟩ := exists_linearIndependent' k M.col
  let : Finite κ := Finite.of_injective c hc
  let : Fintype κ := Fintype.ofFinite κ
  have card : Fintype.card κ = M.rank := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp ind,Set.finrank,span,finrank_span_range_col]
  let embed := (Fin.castLEEmb (card ▸ rank)).trans (Fintype.equivFin κ).symm.toEmbedding
  let cols : Fin 2 ↪ Fin 3 := embed.trans ⟨c,hc⟩
  obtain ⟨rows,minor⟩ := exists_row_minor (M.submatrix id cols) (ind.comp embed embed.injective)
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair (Fin.castSucc : Fin 2 → Fin 3) cols
    (Fin.castSucc_injective 2) cols.injective
  refine ⟨σ,rows 0,rows 1,?_⟩
  have e0 : σ 0 = cols 0 := hs 0
  have e1 : σ 1 = cols 1 := hs 1
  rw [det_fin_two] at minor
  rw [det_fin_three]
  simpa [boundaryFrame,submatrix_apply,M,e0,e1] using minor

end DimensionGrowth
