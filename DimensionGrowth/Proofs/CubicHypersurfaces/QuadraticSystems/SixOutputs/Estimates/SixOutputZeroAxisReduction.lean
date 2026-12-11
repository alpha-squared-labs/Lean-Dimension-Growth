/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputCubicAxisProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineFiniteLevelCount
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineFiniteLevelCount
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineBaseRankCriterion

/-! Remaining six-output systems in `Claim.singleLineSmallFibers` after the finite-level and
nonzero residual-axis estimates. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- For six outputs the pure mixed kernel is equivalent to the presence
of a positive-dimensional nonzero geometric fibre. -/
theorem sixOutput_mixedKernel_iff_infiniteLevel {k : Type} [Field k] [IsAlgClosed k]
    (M : NormalForms k 4 6) (line : singleLine M.base) (two : (2:k) ≠ 0) :
    sixOutputMixedKernel M ↔ ∃ y ≠ 0, (M.fiber y).Infinite := by
  constructor
  · rintro ⟨e,A,D,_,nz,ker,output,d₀,d₁,d₂,det⟩
    by_contra! finite
    let : NeZero (2:k) := ⟨two⟩
    have base (x : Vec k 4) (hx : A (baseLineQuadraticValue x) = 0) : x 0 = 0 ∧ x 1 = 0 := by
      have member : baseLineQuadraticValue x ∈ A.ker := hx
      obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (ker ▸ member)
      have h₀ : a*D 0 = x 0^2 := congrFun eq 0
      have h₁ : a*D 2 = x 1^2 := congrFun eq 2
      exact ⟨sq_eq_zero_iff.mp (by simpa [d₀] using h₀.symm),
        sq_eq_zero_iff.mp (by simpa [d₂] using h₁.symm)⟩
    have minors (i j : Fin 4) : BaseLineSix.minor D i j = 0 := by
      fin_cases i <;> fin_cases j <;> simp [BaseLineSix.minor,BaseLineSix.up,BaseLineSix.down,d₀,d₁,d₂,det]
    have killed : D ∈ A.ker := ker ▸ Submodule.mem_span_singleton_self _
    exact nz (baseRank_disjoint M e A output base
      (singleLine_finiteLevels_baseRank M line two finite) D killed minors)
  rintro ⟨y,ny,inf⟩
  obtain ⟨e,A,D,onto,nz,ker,output,_,mixed | finite⟩ := BaseLineSix.singleLine_dichotomy M line
  · exact ⟨e,A,D,onto,nz,ker,output,mixed⟩
  exact (inf (finite.1 y ny)).elim

/-- The pure mixed projection kernel drops rank at an actual projective
base point. The residual vanishes on every such direction in this frame. -/
def sixOutputZeroAxisSystem {k : Type} [Field k] (M : NormalForms k 4 6) : Prop :=
  singleLine M.base ∧ M.genericallyFinite ∧ (∀ y ≠ 0, affineDim (M.fiber y) ≤ 1) ∧
    sixOutputMixedKernel M ∧ (∃ p ≠ 0, M.mapValue p = 0 ∧ (jacobian M.outputs p).rank = 1) ∧
    ∀ p ≠ 0, M.mapValue p = 0 → (jacobian M.outputs p).rank = 1 → eval p M.residual = 0

/-- At each original vertex dimension the remaining sharp bound is
equivalent to that for the six-output zero-axis family. -/
theorem sixOutput_singleLine_iff_zeroAxis_of_rows (ordinary : SixOutputCubicAxisRows)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ singleLineSmallFibreModel 6 F) ↔
    sharp K n (fun F _ ↦ geomNormal F 4 6 sixOutputZeroAxisSystem) := by
  rw [sixOutput_singleLine_iff_mixedKernel]
  constructor
  · rintro ⟨c,pos,count⟩
    refine ⟨c,pos,?_⟩
    rintro F geo B hb ⟨M,present,line,gen,small,mixed,_,_⟩
    exact count F geo B hb ⟨M,present,line,gen,small,mixed⟩
  rintro ⟨a,pa,zeroAxis⟩
  obtain ⟨c,_,cubic⟩ := sixOutput_cubicAxis_sharp_of_rows ordinary K n
  refine ⟨max a c,lt_max_of_lt_left pa,?_⟩
  rintro F geo B hb ⟨M,present,line,gen,small,mixed⟩
  by_cases marked : ∃ p ≠ 0, M.mapValue p = 0 ∧ (jacobian M.outputs p).rank = 1 ∧ eval p M.residual ≠ 0
  · exact (cubic F geo B hb ⟨M,present,line,gen,small,marked⟩).weaken
      (mul_le_mul_of_nonneg_right (le_max_right a c) (by positivity))
  obtain ⟨y,ny,inf⟩ := (sixOutput_mixedKernel_iff_infiniteLevel M line (by norm_num)).mp mixed
  have point := (singleLine_finite_or_rankOne M line (by norm_num) gen small).resolve_left
    (fun all ↦ inf (all y ny))
  have van p (np : p ≠ 0) (on : M.mapValue p = 0) (one : (jacobian M.outputs p).rank = 1) :
      eval p M.residual = 0 := by
    by_contra nz
    exact marked ⟨p,np,on,one,nz⟩
  exact (zeroAxis F geo B hb ⟨M,present,line,gen,small,mixed,point,van⟩).weaken
    (mul_le_mul_of_nonneg_right (le_max_left a _) (by positivity))

end DimensionGrowth
