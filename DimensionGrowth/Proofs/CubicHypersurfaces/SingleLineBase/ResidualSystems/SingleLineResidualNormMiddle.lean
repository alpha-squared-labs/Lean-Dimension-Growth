/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.ResidualSystems.SingleLineResidualNormQuotient
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneMiddle
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyDisplacements
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeMinima

/-! Remove the small-height full inverse images of binary norm planes from the
remaining four- and five-output number-field estimates. -/
public noncomputable section
open Module
namespace DimensionGrowth

/-- Every rational subspace of every available binary direction, together
with its vertices, exceeds its counting threshold at this height. -/
@[expose] def largeNormSubspaces {K : Type} [Field K] [NumberField K] {n : ℕ} (s : ℕ) (F : Poly K n) (B J : ℝ) : Prop :=
  ∀ D, quotientNormPlane s F D → ∀ U ≤ D, 2≤finrank K U → J*B^(finrank K U-2)<planeHeight U

/-- In each remaining original inverse image there are at most O(B²) actual
integral directions of width B, uniformly in the equation and its norm plane. -/
theorem largeNormSubspaces_shortDirections (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C> (0:ℝ), ∀ (s : ℕ) (F : Poly K n) (D : Submodule K (Vec K n)) (B J : ℝ), 1≤B → 1≤J →
      largeNormSubspaces s F B J → quotientNormPlane s F D →
      CardBound ((D : Set _) ∩ integralBox K n B) (C*B^2) := by
  obtain ⟨C,unit,count⟩ := shortSubspaceBox_count latticeMinima K n
  have cp := zero_lt_one.trans_le unit
  refine ⟨C,cp,?_⟩
  intro s F D B J big one large plane
  let U := integralBoxSpan D B
  have data := count D B big
  apply data.weaken
  have hp : 0<planeHeight U := Height.mulHeight_pos _
  apply (div_le_iff₀ hp).mpr
  by_cases dim : 2≤finrank K U
  · have h : B^(finrank K U-2) ≤ planeHeight U := (le_mul_of_one_le_left (by positivity) one).trans
      (large D plane U (integralBoxSpan_le D B) dim).le
    calc
      C*B^(finrank K U) = C*B^2*B^(finrank K U-2) := by
        rw [mul_assoc,←pow_add,show 2+(finrank K U-2)=finrank K U by omega]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (mul_nonneg cp.le (sq_nonneg B))
  have ph : 1≤planeHeight U := Height.one_le_mulHeight _
  change C*B^(finrank K U) ≤ C*B^2*planeHeight U
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ big (by omega)) cp.le).trans
    (le_mul_of_one_le_right (mul_nonneg cp.le (sq_nonneg B)) ph)

private theorem shortFreeCount_iff_largeNormSubspaces (K : Type) [Field K] [NumberField K] (n s : ℕ)
    [Nonempty (Fin n)] (J : ℝ) (hJ : 1≤J) (family : Family K n)
    (fits : ∀ F B, geoForm 3 F → 2≤B → family F B → effective F=s ∧ coeffHeight F≤B) :
    (∃ M≥(1:ℝ), withEpsilon K n (fun F B ↦ family F B ∧ shortFree F (M*B))) ↔
    ∃ M≥(1:ℝ), withEpsilon K n (fun F B ↦ family F B ∧ shortFree F (M*B) ∧
      largeNormSubspaces s F B J) := by
  constructor
  · rintro ⟨M,unit,count⟩
    exact ⟨M,unit,count.monoFamily fun _ _ _ h ↦ ⟨h.1,h.2.1⟩⟩
  rintro ⟨N,nu,large⟩
  obtain ⟨T,tu,small⟩ := quotientNormPlane_smallSubspaceHeight K n s J hJ
  let M := max T N
  refine ⟨M,tu.trans (le_max_left ..),fun ε pos ↦ ?_⟩
  obtain ⟨C,pc,count⟩ := (small.union large) ε pos
  refine ⟨C,pc,?_⟩
  rintro F geo B two ⟨member,free⟩
  have shrink {a : ℝ} (less : a≤M) : shortFree F (a*B) := fun v hv ↦ free v
    ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans (mul_le_mul_of_nonneg_right less (by linarith))⟩
  apply count F geo B two
  by_cases close : ∃ D U, quotientNormPlane s F D ∧ U≤D ∧ 2≤finrank K U ∧ planeHeight U ≤ J*B^(finrank K U-2)
  · exact Or.inl ⟨(fits F B geo two member).1,(fits F B geo two member).2,shrink (le_max_left ..),close⟩
  exact Or.inr ⟨member,shrink (le_max_right ..),fun D plane U sub dimension ↦ lt_of_not_ge (fun h ↦ close ⟨D,U,plane,sub,dimension,h⟩)⟩

private theorem rankOne_middle_fits {K : Type} [Field K] [NumberField K] {n f:ℕ} {F : Poly K n}
    {B : ℝ} (geo : geoForm 3 F) (two : 2≤B) (shape : singleLineRankOneModel f F)
    (coeff : coeffHeight F < B^(19/25:ℝ)) : effective F=f+4 ∧ coeffHeight F≤B := by
  obtain ⟨M,read,_,gen,_⟩ := shape
  refine ⟨genericallyFiniteNormal_effective geo.1 M read gen, coeff.le.trans ?_⟩
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤B) (by norm_num : (19/25:ℝ)≤1)

/-- For the four-output ten-coordinate middle interval it is sufficient and
necessary to count the rank-one cases in which each full inverse image D has
height above `J B²`, each three-space inside D has height above `J B`,
and each two-space inside D has height above `J`. -/
theorem singleLineFourTenCount_iff_largeNormSubspaces (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] (J : ℝ) (hJ : 1≤J) : singleLineFourTenCount K ↔
    ∃ M≥(1:ℝ),withEpsilon K 10 (fun F B ↦ singleLineRankOneModel 4 F ∧
      B^(4/7:ℝ)<coeffHeight F ∧ coeffHeight F<B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      largeNormSubspaces 8 F B J) := by
  let family : Family K 10 := fun F B ↦ singleLineRankOneModel 4 F ∧ B^(4/7:ℝ)<coeffHeight F ∧ coeffHeight F<B^(19/25:ℝ)
  have reduce := shortFreeCount_iff_largeNormSubspaces K 10 8 J hJ family
    (fun F B geo two h ↦ rankOne_middle_fits geo two h.1 h.2.2)
  exact (singleLineFourTenCount_iff_rankOne seven K).trans (by simpa only [family,and_assoc] using reduce)

/-- The analogous remaining five-output subfamily in an original ambient
space of dimension `n` must exceed all relative subspace thresholds, including `J B^(n−9)` for the full inverse image. -/
theorem fiveSingleLineMiddleCount_iff_largeNormSubspaces (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 9≤n) (J : ℝ) (hJ : 1≤J) :
    fiveSingleLineMiddleCount K n fiveSingleLineFiniteLevels 4 ↔
    ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ singularCodim F 3 ∧ singleLineRankOneModel 5 F ∧
      B^(((n-9:ℕ):ℝ)/4)<coeffHeight F ∧ coeffHeight F<B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      largeNormSubspaces 9 F B J) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let family : Family K n := fun F B ↦ singularCodim F 3 ∧ singleLineRankOneModel 5 F ∧
    B^(((n-9:ℕ):ℝ)/4)<coeffHeight F ∧ coeffHeight F<B^(19/25:ℝ)
  have reduce := shortFreeCount_iff_largeNormSubspaces K n 9 J hJ family
    (fun F B geo two h ↦ rankOne_middle_fits geo two h.2.1 h.2.2.2)
  exact (fiveSingleLineMiddleCount_iff_rankOne seven K n).trans (by
    simpa only [fiveSingleLineMiddleCount,family,and_assoc] using reduce)

end DimensionGrowth
