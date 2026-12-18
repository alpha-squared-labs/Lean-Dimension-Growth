/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.DoubleFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareOriginalFlagClasses
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareOriginalFlagClasses
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexBoxes
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFibreDifferences
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.LinearPointHeights
import Mathlib.Tactic

/-! Occupied residue classes of the linear singular space, both in
one hyperplane and in the whole ambient box. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth.SharpDouble
open BinaryOutputCoordinates.SquareFrame

theorem classes (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C > (0:ℝ), ∀ (S : Submodule K (Vec K (m+3))), finrank K S = m+1 →
      ∀ B ≥ (1:ℝ), CardBound (S.mkQ '' integralBox K (m+3) B) (C*planeHeight S*B^2) ∧
      ∀ W : Submodule K (Vec K (m+3)), S ≤ W → finrank K W = m+2 →
        CardBound (S.mkQ '' ((W:Set _) ∩ integralBox K (m+3) B)) (C*planeHeight S*(1+B/planeHeight W)) := by
  obtain ⟨d,done,c,co,shifts⟩ := integralFlagClassMultiplicity K (m+3)
  obtain ⟨b,bo,pack⟩ := subspaceBox_height_count K (m+3)
  have dp := zero_lt_one.trans_le done
  have cp := zero_lt_one.trans_le co
  have bpos := zero_lt_one.trans_le bo
  refine ⟨2*c*b*d^(m+3),by positivity,?_⟩
  intro S dim B one
  have bp := zero_lt_one.trans_le one
  have hp : 0 < planeHeight S := Height.mulHeight_pos _
  have cost (W : Submodule K (Vec K (m+3))) (sub : S ≤ W)
      (r : ℕ) (rank : finrank K W = r+1) (X : ℝ)
      (fit : (d*B)^r+(d*B)^(r+1)/planeHeight W ≤ 2*d^(m+3)*X*B^(m+1)) :
      CardBound (S.mkQ '' ((W:Set _) ∩ integralBox K (m+3) B)) (2*c*b*d^(m+3)*planeHeight S*X) := by
    obtain ⟨finite,cap⟩ := shifts S W sub B one
    have upper := pack W r rank 0 (d*B) (one_le_mul_of_one_le_of_one_le done one)
    rw [dim] at cap
    refine ⟨finite,le_of_mul_le_mul_right (cap.trans ?_) (pow_pos bp (m+1))⟩
    refine (mul_le_mul_of_nonneg_left (upper.2.trans (mul_le_mul_of_nonneg_left fit bpos.le))
      (by positivity : 0 ≤ c*planeHeight S)).trans_eq ?_
    ring
  constructor
  · have t := cost ⊤ le_top (m+2) (by rw [finrank_top,finrank_fin_fun]) (B^2) (by
      have big := one_le_mul_of_one_le_of_one_le done one
      exact (add_le_add (pow_le_pow_right₀ big (by omega : m+2 ≤ m+2+1))
        (div_le_self (by positivity) (Height.one_le_mulHeight _))).trans_eq (by
          simp only [mul_pow,pow_add]; ring))
    simpa using t
  · intro W sub rank
    refine cost W sub (m+1) rank _ ?_
    have wp : 0 < planeHeight W := Height.mulHeight_pos _
    calc
      _ ≤ d^(m+3)*B^(m+1)+d^(m+3)*B^(m+2)/planeHeight W := by
        simp only [mul_pow]
        exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ done (by omega)) (by positivity))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ done (by omega)) (by positivity)) wp.le)
      _ ≤ _ := by
        rw [show m+2=m+1+1 by omega,pow_succ B (m+1)]
        calc
          _ = 1*d^(m+3)*(1+B/planeHeight W)*B^(m+1) := by ring
          _ ≤ _ := by gcongr;norm_num

theorem rankCost (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C > (0:ℝ), ∀ (U : Submodule K (Vec K n)) (r : ℕ), finrank K U ≤ r →
      ∀ x : Vec K n, ∀ B ≥ (1:ℝ), CardBound (translateSet U x ∩ integralBox K n B) (C*B^r) := by
  obtain ⟨A,ha,lattice⟩ := latticeMinima K n
  refine ⟨A,zero_lt_one.trans_le ha,?_⟩
  intro U r rk x B bo
  have bp := zero_lt_one.trans_le bo
  refine ((lattice U).2.2 x B bo).weaken (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans ha))
  calc
    _ ≤ ∏ _i : Fin (finrank K U), B := by
      apply Finset.prod_le_prod₀ (fun i _ ↦ le_trans zero_le_one (le_max_left ..))
      intro i _
      exact max_le bo (div_le_self bp.le (relMinimum_one_le U (by omega) i.isLt))
    _ ≤ _ := by simpa using pow_le_pow_right₀ bo rk

end DimensionGrowth.SharpDouble
