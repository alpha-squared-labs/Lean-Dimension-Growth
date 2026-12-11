/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryCentreSpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryBasePointCoordinates
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOneTraceSection
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryBaseFreeCoordinates

/-! The ranks of the projection centre over the given field. A rank-one
centre determines a rational base point even if its matrix has no square
root over that field. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k]

theorem fiveTernary_centreRank_cases (M : NormalForms k 3 5) :
    ternaryProjectionRank 1 M ∨ ternaryProjectionRank 2 M ∨ ternaryFullRankCentre M := by
  obtain ⟨L,c,onto,nc,ker,read⟩ := fiveTernary_projectionCentre M
  let A := sixTernarySymmetric c
  have nz : A.rank≠0 := by
    intro zero
    have bot := Submodule.finrank_eq_zero.mp (A.finrank_span_range_row.trans zero)
    have van : A=0 := by
      ext i j
      have mem : A.row i∈Submodule.span k (Set.range A.row) := Submodule.subset_span (Set.mem_range_self i)
      rw [bot] at mem
      exact congrFun (show A.row i=0 from mem) j
    exact nc (sixTernarySymmetric_injective (van.trans (map_zero _).symm))
  have cap : A.rank≤3 := Matrix.rank_le_width A
  rcases (show A.rank=1 ∨ A.rank=2 ∨ A.rank=3 by omega) with h|h|h
  · exact Or.inl ⟨L,c,onto,ker,read,h⟩
  · exact Or.inr (Or.inl ⟨L,c,onto,ker,read,h⟩)
  · exact Or.inr (Or.inr ⟨L,c,onto,ker,read,h⟩)

/-- If the centre matrix has rank one, either field coordinate change may
be taken over the ground field, including a finite residue field. -/
theorem fiveTernary_rankOne_coordinates (M : NormalForms k 3 5) (rank : ternaryProjectionRank 1 M) :
    ∃ (S : Vec k 3 ≃ₗ[k] Vec k 3) (T : Vec k 5 ≃ₗ[k] Vec k 5),
      ∀ x,T (M.mapValue x)=ternarySquareCentreMap (S x) := by
  obtain ⟨L,c,_,ker,values,one⟩ := rank
  obtain ⟨j,u,v,uj,eq⟩ := determinantRankOne_normalized (sixTernarySymmetric c) one.le
  have sym := symmetricEntries_symm c
  have row (i : Fin 3) : v i=v j*u i := by
    simpa only [eq,vecMulVec_apply,uj,one_mul,mul_comm (u i)] using sym.apply i j
  have eqc : c=v j • sixTernarySquare u := by
    apply sixTernarySymmetric_injective
    rw [map_smul,sixTernarySymmetric_square,eq]
    ext a b
    change u a*v b=v j*(u a*u b)
    rw [row b];ring
  have nv : v j≠0 := by
    intro h
    rw [eqc,h,zero_smul,map_zero,Matrix.rank_zero] at one
    contradiction
  have vanish : L c=0 := (show c∈L.ker from ker ▸ Submodule.mem_span_singleton_self c)
  rw [eqc,map_smul,values] at vanish
  apply fiveTernary_basePoint_coordinates
  by_contra! free
  have zero : u=0 := (M.baseFree_zeroFibre free ▸
    (show u∈M.fiber 0 from (smul_eq_zero.mp vanish).resolve_left nv) : u∈({0}:Set _))
  exact zero_ne_one ((congrFun zero j).symm.trans uj)

end DimensionGrowth
