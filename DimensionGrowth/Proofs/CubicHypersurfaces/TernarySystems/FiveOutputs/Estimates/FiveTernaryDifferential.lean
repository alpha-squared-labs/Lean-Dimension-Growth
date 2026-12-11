/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryProjectionCentre
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineDifferential
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRanks

/-! The Jacobian of five independent ternary quadrics has rank at
least two at every nonzero normal displacement, and rank three on
at least one of the three original coordinate axes. -/

@[expose] public noncomputable section
open Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [NeZero (2:k)]

private def squareDifferential (p : Vec k 3) : Vec k 3 →ₗ[k] Vec k 6 where
  toFun t := ![p 0*t 0+t 0*p 0,p 0*t 1+t 0*p 1,p 0*t 2+t 0*p 2,
    p 1*t 1+t 1*p 1,p 1*t 2+t 1*p 2,p 2*t 2+t 2*p 2]
  map_add' x y := by funext i;fin_cases i <;> simp <;> ring
  map_smul' s x := by funext i;fin_cases i <;> simp <;> ring

private theorem squareDifferential_injective (p : Vec k 3) (nz : p≠0) :
    Function.Injective (squareDifferential p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x zero
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  change p i≠0 at hi
  have pair (j l : Fin 3) : p j*x l+x j*p l=0 := by
    have entry (s : Fin 6) := congrFun zero s
    have swap (a b c d : k) (h : a*b+c*d=0) : d*c+b*a=0 := by linear_combination h
    fin_cases j <;> fin_cases l
    · exact entry 0
    · exact entry 1
    · exact entry 2
    · exact swap _ _ _ _ (entry 1)
    · exact entry 3
    · exact entry 4
    · exact swap _ _ _ _ (entry 2)
    · exact swap _ _ _ _ (entry 4)
    · exact entry 5
  have line : (2:k)*p i*x i=0 := by linear_combination pair i i
  have xi : x i=0 := (mul_eq_zero.mp line).resolve_left (mul_ne_zero (NeZero.ne _) hi)
  exact funext fun j ↦ (mul_eq_zero.mp (show p i*x j=0 by simpa [xi] using pair i j)).resolve_left hi

private theorem projectedDifferential (M : NormalForms k 3 5) (L : Vec k 6 →ₗ[k] Vec k 5)
    (values : ∀ x,L (sixTernarySquare x)=M.mapValue x) (p : Vec k 3) :
    (jacobian M.outputs p).mulVecLin=L.comp (squareDifferential p) := by
  apply LinearMap.ext
  intro x
  have chord : sixTernarySquare (p+x)-sixTernarySquare (p-x)=(2:k) • squareDifferential p x := by
    funext i;fin_cases i <;> simp [sixTernarySquare,squareDifferential] <;> ring
  have diff := congrArg L chord
  rw [map_sub,map_smul,values,values,M.quadraticValue_chord] at diff
  exact (smul_right_injective _ (NeZero.ne (2:k))) diff

/-- The one omitted ternary quadratic can lower each nonzero
differential by at most one rank. -/
theorem fiveTernary_jacobianRank_lower (M : NormalForms k 3 5) (p : Vec k 3) (nz : p≠0) :
    2≤(jacobian M.outputs p).rank := by
  obtain ⟨L,c,_,nc,ker,val⟩ := fiveTernary_projectionCentre M
  let D := squareDifferential p
  have dim : finrank k D.range=3 := (LinearMap.finrank_range_of_inj (squareDifferential_injective p nz)).trans (by simp)
  have balance := subspace_map_nullity L D.range
  have one : finrank k L.ker=1 := by rw [ker,finrank_span_singleton nc]
  have small := (Submodule.finrank_mono (show D.range ⊓ L.ker≤L.ker from inf_le_right)).trans_eq one
  rw [←Matrix.finrank_range_mulVecLin,projectedDifferential M L val,LinearMap.range_comp]
  change 2≤finrank k (D.range.map L)
  omega

/-- The three axis tangent spaces to the Veronese cone have trivial
common intersection. At least one therefore misses the projection centre. -/
theorem fiveTernary_jacobianRank_full (M : NormalForms k 3 5) :
    ∃ p : Vec k 3,(jacobian M.outputs p).rank=3 := by
  obtain ⟨L,c,_,nc,ker,val⟩ := fiveTernary_projectionCentre M
  have one : finrank k L.ker=1 := by rw [ker,finrank_span_singleton nc]
  by_contra! none
  have lift (p : Vec k 3) (nz : p≠0) : ∃ x,squareDifferential p x=c := by
    let D := squareDifferential p
    have dim : finrank k D.range=3 := (LinearMap.finrank_range_of_inj (squareDifferential_injective p nz)).trans (by simp)
    have rank := (jacobian M.outputs p).rank_le_card_width.trans_eq (Fintype.card_fin _)
    have low : (jacobian M.outputs p).rank<3 := lt_of_le_of_ne rank (none p)
    rw [←Matrix.finrank_range_mulVecLin,projectedDifferential M L val,LinearMap.range_comp] at low
    have balance := subspace_map_nullity L D.range
    have eq : D.range ⊓ L.ker=L.ker := Submodule.eq_of_le_of_finrank_le inf_le_right (by
      change finrank k (D.range.map L)<3 at low;omega)
    have inside : c∈L.ker := ker ▸ Submodule.mem_span_singleton_self c
    exact (show L.ker≤D.range from eq ▸ inf_le_left) inside
  obtain ⟨x,hx⟩ := lift ![1,0,0] (fun z ↦ one_ne_zero (congrFun z 0))
  obtain ⟨y,hy⟩ := lift ![0,1,0] (fun z ↦ one_ne_zero (congrFun z 1))
  obtain ⟨z,hz⟩ := lift ![0,0,1] (fun z ↦ one_ne_zero (congrFun z 2))
  apply nc
  funext i
  fin_cases i
  · simpa [squareDifferential] using (congrFun hy 0).symm
  · simpa [squareDifferential] using (congrFun hz 1).symm
  · simpa [squareDifferential] using (congrFun hy 2).symm
  · simpa [squareDifferential] using (congrFun hx 3).symm
  · simpa [squareDifferential] using (congrFun hx 4).symm
  · simpa [squareDifferential] using (congrFun hx 5).symm

end DimensionGrowth
