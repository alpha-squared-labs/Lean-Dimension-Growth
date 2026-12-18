/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeMinima
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.MainTheorem
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldReduction
public import DimensionGrowth.Sharp.SevenWitness
public import DimensionGrowth.Sharp.CubicRankSeven
public import DimensionGrowth.Sharp.CubicSixfold
import Mathlib.Tactic

/-! Exact endpoint. Adapted from SevenfoldReduction. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth


def Claim.sharpSevenInitial : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : ℝ), 0 < A → sharp K 9
    (fun F B ↦ singularCodim F 1 ∨ effective F ≤ 7 ∨ ¬shortFree F (A*B))

theorem Result.sharpSevenInitial : Claim.sharpSevenInitial := by
  intro K _ _ A hp
  obtain ⟨a,ha,low⟩ := Result.cubicFiveBase K 9 (by decide)
  obtain ⟨b,hb,bad⟩ := Result.cubicNonnormalSmall K 9 (by decide)
  obtain ⟨c,hc,vtx⟩ := Result.sharpVertex K 1 8 3 (by decide) (by decide)
    (fun _ ↦ Result.cubicSixfold K) A hp
  refine ⟨a+b+c,by positivity,?_⟩
  intro F geo B hB family
  have bp : 0 < B := by linarith
  simp only [Nat.cast_ofNat,show (9:ℝ)-2=7 by norm_num,add_zero,Real.rpow_ofNat]
  by_cases small : effective F ≤ 7
  · exact (low F geo small B hB).weaken
      (mul_le_mul_of_nonneg_right (by linarith : a ≤ a+b+c) (by positivity))
  rcases family with h|h|h
  · exact (bad F geo h B hB).weaken
      (mul_le_mul_of_nonneg_right (by linarith : b ≤ a+b+c) (by positivity))
  · exact (small h).elim
  obtain ⟨G,Q,sur,eq,short⟩ := shortVertexLine_quotient (m:=8) (by omega : 8 ≤ effective F) (mul_pos hp bp).le h
  exact (vtx F G Q geo sur eq B hB short).weaken
    (mul_le_mul_of_nonneg_right (by linarith : c ≤ a+b+c) (by positivity))

def Claim.sharpSevenGauss : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], sharp K 9 (fun F _ ↦
    6 ≤ affineDim (gaussCone (geometric F)) ∨ affineDim (singularCone (geometric F)) ≤ 4)

theorem Result.sharpSevenGauss : Claim.sharpSevenGauss := by
  intro K _ _
  obtain ⟨M,A,C,hM,hA,hC,rest⟩ := SharpSeven.outside K
  obtain ⟨D,hD,proper⟩ := Result.cubicShortIntegral K 9 (by decide) hA
  obtain ⟨E,hE,init⟩ := Result.sharpSevenInitial K M hM
  refine ⟨E+(C+D),by positivity,?_⟩
  intro F geo B hB scope
  have bp : 0 < B := by linarith
  by_cases excluded : singularCodim F 1 ∨ effective F ≤ 7 ∨ ¬shortFree F (M*B)
  · exact (init F geo B hB excluded).weaken
      (mul_le_mul_of_nonneg_right (by linarith : E ≤ E+(C+D)) (by positivity))
  push Not at excluded
  obtain ⟨normal,high,free⟩ := excluded
  have hR := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow
    (by linarith : 1 ≤ B) (by norm_num : 0 ≤ (5/8:ℝ)))
  have est := proper F B _ geo normal (by omega) hB hR (by norm_num)
  norm_num at est
  have other := rest F B geo hB normal high free scope
  norm_num at other
  norm_num
  apply ((other.union est).weaken (show C*B^7+D*B^7 ≤ (E+(C+D))*B^7 by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))).subset
  intro p hp
  by_cases hit : shortIntegralSection F p.rep (A*B^(5/8:ℝ))
  · exact Or.inr ⟨hp,hit⟩
  · exact Or.inl ⟨hp,hit⟩

end DimensionGrowth
