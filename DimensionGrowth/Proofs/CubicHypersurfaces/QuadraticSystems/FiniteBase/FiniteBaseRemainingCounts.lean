/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseOriginalHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.IndependentSixfolds
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpaceNormalModel
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldReduction
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface

/-! The two conclusions of `Claim.finiteFourNormalBase` at the original projective height.
The residual families below are equivalent to `Claim.finiteFourNormalBase` with its stated
number-field counting parents. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def finiteBaseSmallImageRemaining : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
  withEpsilon K n (fun F B ↦ 10≤n ∧ 8≤effective F ∧ coeffHeight F<B^(19/25:ℝ) ∧
    ¬(determinantSection (geometric F) 1 ∨ withNormal F 3 (fun f _ ↦ 5≤f)) ∧
    withNormal F 4 (fun f M ↦ 4≤f ∧ f≤5 ∧ M.base.Finite ∧ ¬M.genericallyFinite))

/-- The range six through ten has full generic rank except on the
six-output subfamily already counted by `Claim.descendedSingularPlane`. At six outputs only
genuinely non-descended models admitting a singular lift at a ramified
base point remain. At eight or more there is a ground-field presentation. -/
def finiteBaseRemainingSharpModel {K : Type} [Field K] {n : ℕ} (F : Poly K n) : Prop :=
  withNormal F 4 (fun f M ↦ 6≤f ∧ f≤10 ∧ M.base.Finite ∧ M.genericallyFinite ∧
    (f=6 → (¬∃ H : NormalForms K 4 6,H.hasModel F) ∧ ramifiedResidualBase M) ∧
    (8≤f → ∃ H : NormalForms K 4 f,H.hasModel F))

private theorem finiteBase_sharp_iff (ground : Claim.descendedSingularPlane)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ withNormal F 4 (fun f M ↦ 6≤f ∧ M.base.Finite)) ↔
    sharp K n (fun F _ ↦ finiteBaseRemainingSharpModel F) := by
  constructor
  · rintro ⟨C,pos,count⟩
    refine ⟨C,pos,?_⟩
    rintro F geo B two ⟨f,M,model,lo,_,finite,_⟩
    exact count F geo B two ⟨f,M,model,lo,finite⟩
  rintro ⟨D,_,rem⟩
  obtain ⟨C,pos,paid⟩ := ground K n
  refine ⟨max C D,pos.trans_le (le_max_left ..),?_⟩
  rintro F geo B two ⟨f,M,model,lo,finite⟩
  by_cases over : ∃ H : NormalForms K 4 6,H.hasModel F
  · exact (paid F geo B two over).weaken (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  apply (CardBound.weaken (b:=_) _ (mul_le_mul_of_nonneg_right (le_max_right C D) (by positivity)))
  apply rem F geo B two
  have num := quaternaryOutputs_variationDimension M ⊥ ⊥ (by intro z hz x; rw [show z=0 from (Submodule.mem_bot _).mp hz,add_zero,sub_self]; exact Submodule.zero_mem _)
  have cap : f≤10 := by simpa only [finrank_bot,Nat.sub_zero,zero_add,show Nat.multichoose 4 2=10 by rw [Nat.multichoose_eq]; decide] using num
  have gen : M.genericallyFinite := by
    rcases (show f=6 ∨ 7≤f by omega) with rfl|large
    · by_contra no
      exact over (sixQuaternary_geometricSmallImage_groundModel geo.1 M model no)
    exact quaternary_sevenOutputs_genericallyFinite M large
  refine ⟨f,M,model,lo,cap,finite,gen,?_,fun large ↦ quaternary_eightOutputs_ground geo.1 large M model⟩
  rintro rfl
  refine ⟨over,?_⟩
  by_contra no
  exact over (quaternary_original_ground_of_obstruction geo.1 M model gen (Or.inr ⟨finite,no⟩))

/-- Fixed-number-field constants remain uniform in the cubic, its
geometric presentations, coefficient height and every vertex coordinate. -/
theorem finiteFourNormalBase_iff_originalCounts (small : Claim.basesThroughFive) (ground : Claim.descendedSingularPlane)
    (ternary : Claim.ternaryQuadricsOrRankOneSection) (seven : Claim.cubicSevenfolds) (cut : Claim.strongCoefficientCutoff) :
    Claim.finiteFourNormalBase ↔ finiteBaseFourMiddle ∧ finiteBaseFiveMiddle ∧ finiteBaseSmallImageRemaining ∧
      ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),sharp K n (fun F _ ↦ finiteBaseRemainingSharpModel F) := by
  constructor
  · intro all
    have both := (finiteBase_genericFourFive_iff_middle seven).mp (by
      intro K _ _ n
      apply (all K n).1.monoFamily
      rintro F _ _ ⟨f,M,form,_,_,finite,_⟩
      exact ⟨f,M,form,finite⟩)
    refine ⟨both.1,both.2,?_,fun K _ _ n ↦ (finiteBase_sharp_iff ground K n).mp (all K n).2⟩
    intro K _ _ n
    apply (all K n).1.monoFamily
    rintro F B geo ⟨_,_,_,_,f,M,model,_,_,base,_⟩
    exact ⟨f,M,model,base⟩
  rintro ⟨four,five,smaller,other⟩ K _ _ n
  have high := (finiteBase_sharp_iff ground K n).mpr (other K n)
  refine ⟨?_,high⟩
  have generic := (finiteBase_genericFourFive_iff_middle seven).mpr ⟨four,five⟩ K n
  by_cases low : n≤9
  · by_cases height : 8≤n
    · rcases (show n=8 ∨ n=9 by omega) with rfl|rfl
      · have all : withEpsilon K 8 (fun _ _ ↦ True) := fun ε ep ↦ cubicEstimate_of_variety (cubicSixfolds_proved K 7 ε ep)
        exact all.monoFamily fun _ _ _ _ ↦ trivial
      have all : withEpsilon K 9 (fun _ _ ↦ True) := fun ε ep ↦ cubicEstimate_of_variety (seven K 8 ε ep)
      exact all.monoFamily fun _ _ _ _ ↦ trivial
    exact (small K n).monoFamily fun F _ _ _ ↦ (effective_le_variables F).trans (by omega)
  apply (((small K n).union (cut K n)).union (((ternary K n).withEpsilon.union generic).union
    ((smaller K n).union high.withEpsilon))).monoFamily
  rintro F B geo ⟨f,M,model,base⟩
  by_cases tiny : effective F≤7
  · exact Or.inl (Or.inl tiny)
  by_cases big : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl (Or.inr ⟨by omega,big⟩)
  by_cases c1 : determinantSection (geometric F) 1 ∨ withNormal F 3 (fun f _ ↦ 5≤f)
  · exact Or.inr (Or.inl (Or.inl c1))
  by_cases many : 6≤f
  · exact Or.inr (Or.inr (Or.inr ⟨f,M,model,many,base⟩))
  have eff : effective F≤f+4 := by
    rw [←effective_baseChange (E:=Alg K) F]
    change effective (geometric F)≤f+4
    simpa [finrank_prod] using effective_le_presentation model
  have start : 4≤f := by omega
  by_cases gen : M.genericallyFinite
  · exact Or.inr (Or.inl (Or.inr ⟨f,M,model,start,by omega,base,gen⟩))
  exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,lt_of_not_ge big,c1,f,M,model,start,by omega,base,gen⟩))

end DimensionGrowth
