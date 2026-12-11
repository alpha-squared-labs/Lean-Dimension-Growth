/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.EffectiveQuotientWidthCount
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceBaseWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBaseWeights

/-! Four original vertex directions suffice for the width argument in
eight effective variables, independently of the type of the pencil. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem eightEffective_weightSplit {k : Type} [Field k] {G : Poly k 8} {w : Vec ℝ 8}
    (hom : G.IsHomogeneous 3) (eff : effective G=8) (weights : normalWeights G w) :
    (∑ i,w i)≤4 ∨ ∃ p, G.degreeOf p=1 ∧ (∑ j ∈ Finset.univ.erase p,w j)≤5 := by
  classical
  let σ := Tuple.sort w
  let u := w ∘ σ
  have ordered : Monotone u := Tuple.monotone_sort w
  by_cases light : u 7 ≤ 1/2
  · left
    calc
      _ ≤ ∑ _ : Fin 8, (1/2:ℝ) := Finset.sum_le_sum fun i _ ↦
        ((congrArg w (σ.apply_symm_apply i)).symm.trans_le
          (ordered (show σ.symm i ≤ (7:Fin 8) from Fin.le_last _))).trans light
      _ = _ := by norm_num
  right
  have triple : u 0+u 1+u 6 ≤ 1 := cubicPartial_weightTriple (m:=6) hom eff weights
  have total : ∑ i,w i=u 0+u 1+u 2+u 3+u 4+u 5+u 6+u 7 := by
    rw [← Equiv.sum_comp σ w]
    simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
    rfl
  have erased := Finset.univ.sum_erase_add w (Finset.mem_univ (σ 7))
  have unit (i : Fin 8) : u i ≤ 1 := (weights.1 _).2
  refine ⟨σ 7,le_antisymm (heavyWeight_degreeOf_le_one weights (lt_of_not_ge light))
    (effective_degreeOf_pos eff _),?_⟩
  change (∑ j ∈ Finset.univ.erase (σ 7),w j)+u 7=∑ j,w j at erased
  linarith [unit 2,unit 3,unit 4,unit 5]

/-- In at least twelve original coordinates the small-coefficient,
short-free case of every cubic of effective rank eight has the
projective estimate over each fixed number field. -/
theorem eightEffective_largeAmbient_shortFree (boxes : Claim.boxesAndGrid) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 12≤n) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=8 ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧
      shortFree F (M*B)) := by
  have room : (4:ℝ) ≤ (n-8:ℕ) := by exact_mod_cast (show 4≤n-8 by omega)
  exact effectiveQuotient_shortFree_of_weightSplit boxes K n 7 (by decide) (by omega)
    4 5 (by norm_num) (by norm_num) ((by norm_num : (19/25:ℝ)*4≤4).trans room)
    ((by norm_num : (19/25:ℝ)*5≤4).trans room) (fun _ _ ↦ eightEffective_weightSplit)

end DimensionGrowth
