/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.RatioCover
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannHeightCount
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import Mathlib.Tactic

/-! An exact Grassmann height bound. The first-column shears of the
original library already give the entire product of relative ratios
needed by the preceding summation lemma. -/
@[expose] public noncomputable section
open Module
namespace DimensionGrowth

theorem sharpFrameCountSucc (K : Type) [Field K] [NumberField K] (n r : ℕ) :
    ∃ C > (0:ℝ), ∀ D ≥ (1:ℝ),
      CardBound {U : Submodule K (Vec K (n+1)) | finrank K U = r+1 ∧ planeHeight U ≤ D}
        (C*D^(n+1)) := by
  classical
  let N := (r+1)*(n+1)
  let chart : Chart (Alg K) N := ⟨[], []⟩
  have complexityAll : complexity (Set.univ : Set (Vec (Alg K) N)) (N+1) :=
    ⟨by omega,[chart],by simp,by simp [chart,Chart.bounded],by simp [chart,Chart.carrier]⟩
  have geom : dimAtMost (Set.univ : Set (Vec (Alg K) N)) (((r+1)*(n+1)-0:ℕ):ℤ) :=
    Or.inr ⟨N,affineDim_univ N,by simp [N]⟩
  obtain ⟨G,one,frames⟩ := grassmannFrame_count K (N+1) r n
  obtain ⟨M,hM,mins⟩ := latticeMinima K (n+1)
  have gp := zero_lt_one.trans_le one
  have mp := zero_lt_one.trans_le hM
  refine ⟨G*(4^(r+1)*M)^(n+1)*2^(r+1),by positivity,?_⟩
  intro D hd
  let S := {U : Submodule K (Vec K (n+1)) | finrank K U = r+1 ∧ planeHeight U ≤ D}
  let μ (U : Submodule K (Vec K (n+1))) (i : Fin (r+1)) := relMinimum U (i.val+1)
  have minimum : ∀ U ∈ S, 1 ≤ μ U 0 ∧ (∀ i, μ U 0 ≤ μ U i) ∧ (∏ i, μ U i) ≤ M*D := by
    rintro U ⟨dim,small⟩
    refine ⟨relMinimum_one_le U (by simp) (by simp [dim]),
      fun i ↦ relMinimum_mono U (by simp) (by omega),?_⟩
    have prod := (mins U).2.1
    rw [dim] at prod
    exact prod.trans (mul_le_mul_of_nonneg_left small mp.le)
  refine (SharpBox.sumProfiles r n S μ (one_le_mul_of_one_le_of_one_le hM hd)
    gp.le minimum ?_).weaken (le_of_eq ?_)
  · intro L unit order _
    let T := {U ∈ S | ∀ i, 2*μ U i ≤ L i}
    have inside : ∀ U ∈ T, ∃ z : Fin (r+1) → Vec K (n+1), LinearIndependent K z ∧
        Submodule.span K (Set.range z) = U ∧ ∀ i, z i ∈ integralBox K (n+1) (L i) :=
      fun U h ↦ frame_of_minimumWidths U h.1.1 L h.2
    simpa only [pow_zero,div_one] using
      frames T Set.univ 0 L (Nat.zero_le _) unit order complexityAll geom inside
        (fun _ _ _ ↦ Set.mem_univ _)
  · rw [←mul_assoc (4^(r+1):ℝ) M D,mul_pow _ D]
    ring

def Claim.sharpFrameCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n r : ℕ),
    ∃ C > (0:ℝ), ∀ D ≥ (1:ℝ),
      CardBound {U : Submodule K (Vec K n) | finrank K U = r ∧ planeHeight U ≤ D} (C*D^n)

theorem Result.sharpFrameCount : Claim.sharpFrameCount := by
  intro K _ _ n r
  cases r with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro D hd
    have one : CardBound ({⊥} : Set (Submodule K (Vec K n))) 1 := ⟨Set.finite_singleton _,by simp⟩
    refine (one.subset ?_).weaken (by rw [one_mul]; exact one_le_pow₀ hd)
    exact fun U h ↦ Submodule.finrank_eq_zero.mp h.1
  | succ r =>
    cases n with
    | zero =>
      refine ⟨1,one_pos,?_⟩
      intro D _
      have empty : {U : Submodule K (Vec K 0) | finrank K U = r+1 ∧ planeHeight U ≤ D} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro U ⟨rank,_⟩
        have h := U.finrank_le
        rw [finrank_fin_fun] at h
        omega
      rw [empty]
      exact ⟨Set.finite_empty,by simp⟩
    | succ n => exact sharpFrameCountSucc K n r

end DimensionGrowth
