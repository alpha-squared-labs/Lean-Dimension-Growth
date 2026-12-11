/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NinePositiveGlobalCases
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagOrdinaryAverage
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagProjectiveBox

/-! The remaining nine-effective-variable count in ten and eleven original
coordinates reduces to the nonopposite scalar estimate on the same large
prime as the exceptional shifts. A norm-bounded certificate can exclude
bad reductions and can depend on the cubic and its prescribed flag. -/

@[expose] public noncomputable section
open Module NumberField MvPolynomial
namespace DimensionGrowth

/-- Nonopposite scalar rows needed in the two remaining original ambients.
The certificate only concerns cubics outside the two globally counted
alternatives. The large-prime characteristic threshold and row constants
precede the original equation and the box. -/
def ninePositiveRowCertificates : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),10≤n → n≤11 → ∀ A≥(1:ℝ),
    ∃ (Cₗ : ℝ) (b p : ℕ) (d B₀ : ℝ), ∀ B≥B₀,2≤B → ∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)),
      PositiveFlagBox F H 9 B A → ¬ninePositiveGlobalCase (map (algebraMap (𝓞 K) K) F) →
      ∃ t : 𝓞 K,t≠0 ∧ ((Ideal.span {t}).absNorm:ℝ)≤B^d ∧ ∀ J∈primeDyad K (B^(6/5:ℝ)), t∉J →
        positiveFlagReductionAt F H p J → positiveFlagGeometryAt F H J → sectionVertexReductionAt F H J →
        positiveFlagLocalRowsAt F H J Cₗ b

/-- Once the rank-nine nonopposite row is available away from its
certificate, the retained prime, the opposite term, the deleted endpoints
and the short planes give the entire original integral point count. -/
theorem ninePositive_integral_of_rowCertificates (select : Claim.onePrimeForShifts) (pair : Claim.twoShortDirections)
    (opposite : Claim.fullOppositeRows) (budget : Claim.arithmeticDisplacementBudget)
    (rows : ninePositiveRowCertificates) (K : Type) [Field K] [NumberField K] (n : ℕ)
    (hn : 10≤n) (fit : n≤11) (A : ℝ) (unit : 1≤A) :
    ∃ R≥(1:ℝ),∀ η>(0:ℝ),∃ c>(0:ℝ),∃ B₀ : ℝ,∀ B≥B₀,2≤B →
      ∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)),PositiveFlagBox F H 9 B A →
        let g := map (algebraMap (𝓞 K) K) F
        ¬ninePositiveGlobalCase g → shortFree g (R*B) → CardBound (zeroBox g B) (c*B^((n:ℝ)-2+η)) := by
  classical
  obtain ⟨Cₗ,b,p,d,B₀,certificate⟩ := rows K n hn fit A unit
  obtain ⟨W,hw,U,hu,B₁,regular⟩ := positiveFlag_ordinaryAverages opposite budget K n 9 b (by decide) (by omega) Cₗ
  obtain ⟨C,B₂,hC,primes⟩ := positiveFlagVertex_of_shiftPrime select K n (by omega) A W unit hw (max p 3) d
  obtain ⟨B₃,smallPrime⟩ := positiveFlag_smallPrime K n A
  refine ⟨A,unit,?_⟩
  intro η pos
  obtain ⟨c,pc,B₄,count⟩ := positiveFlag_box_of_offVertexAverage K n 9 b 3 hn A W C Cₗ U η unit hw hC hu pos
  obtain ⟨e,pe,short⟩ := positiveFlag_shortPlaneBox pair K n hn A C η hC pos
  refine ⟨max c e,pc.trans_le (le_max_left ..),max (max B₀ B₁) (max B₂ (max B₃ B₄)),?_⟩
  intro B high two F H data g outside free
  obtain ⟨l,r⟩ := max_le_iff.mp high
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp l
  obtain ⟨h₂,q⟩ := max_le_iff.mp r
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp q
  let E := sectionVertexSpace g H
  have bp : 0≤B := by linarith
  have power := Real.rpow_nonneg bp ((n:ℝ)-2+η)
  by_cases plane : ∃ S≤E,finrank K S=2 ∧ relMinimum S 1*relMinimum S 2≤C*B ∧
      Real.sqrt (relMinimum S 1)*relMinimum S 2≤C*Real.sqrt B ∧ relMinimum S 2≤C*B
  · obtain ⟨S,inE,dim,product,mixed,last⟩ := plane
    have none : shortFree g B := fun v hv ↦ free v
      ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans (le_mul_of_one_le_left bp unit)⟩
    exact (short 9 B F H two data none S inE dim product mixed last).weaken (mul_le_mul_of_nonneg_right (le_max_right ..) power)
  obtain ⟨t,nt,height,keep⟩ := certificate B h₀ two F H data outside
  obtain ⟨I,small,degreeOne,poly⟩ := smallPrime B h₃ F data.geo data.coeff
  obtain ⟨J,large,neq,avoid,raw,shifts,retained,geometry,vertex⟩ :=
    primes F H B h₂ data.geo (data.rank ▸ (by decide : 8≤9)) data.cod data.coeff data.invariant.1
      ((le_max_left ..).trans data.heights) ((le_max_right ..).trans data.heights) data.positiveFlag I small t nt height
  have shrink {z : ℕ} (le : z≤max p 3) : positiveFlagReductionAt F H z J := by
    intro k _ φ res
    have good := retained k φ res
    exact ⟨le.trans_lt good.1,good.2⟩
  let joint : PositiveFlagPrimeBox F H B A W C Cₗ b 3 I J :=
    ⟨small,degreeOne,poly,large,neq,raw,shifts,plane,shrink (le_max_right ..),geometry,vertex,
      keep J large avoid (shrink (le_max_left ..)) geometry vertex⟩
  have mean := regular B h₁ two F H A C data I J joint (2*η) (by linarith)
  exact (count B h₄ two F H data free I J joint mean).weaken (mul_le_mul_of_nonneg_right (le_max_left ..) power)

/-- The additional estimate is the nonopposite row outside its certificate in original ambient
dimensions ten and eleven. The opposite row and large displacements use the general bounds. -/
theorem nineVariableQuadricSpan_of_nonoppositeCertificates (pub : Claim.publishedCounting) (quad : Claim.quadrics)
    (lattice : Claim.latticeMinima) (seven : Claim.cubicSevenfolds) (ind : Claim.fixedFamilyInduction)
    (strong : Claim.strongCoefficientCutoff) (flags : Claim.descendedQuadricFlag)
    (sectionBound : Claim.invariantVertexSmallHeight) (det : Claim.hessianFlagHeight)
    (boxes : Claim.boxesAndGrid) (linear : Claim.maximalLinearComponent)
    (select : Claim.onePrimeForShifts) (pair : Claim.twoShortDirections) (opposite : Claim.fullOppositeRows)
    (budget : Claim.arithmeticDisplacementBudget) (rows : ninePositiveRowCertificates) : Claim.nineVariableQuadricSpan := by
  apply nineVariableQuadricSpan_of_tenElevenOutsideGlobal pub quad lattice seven ind strong flags sectionBound det boxes linear
  intro K _ _ n lo hi
  obtain ⟨M,hM,bound⟩ := positiveFlag_projective_of_integralFamily flags K n 9 (by decide) (by omega)
    (fun F ↦ ¬ninePositiveGlobalCase F) (fun u F h ↦ fun output ↦ h ((ninePositiveGlobalCase_unitScale u F).mp output))
    (ninePositive_integral_of_rowCertificates select pair opposite budget rows K n lo hi)
  refine ⟨M,hM,bound.monoFamily ?_⟩
  rintro F B _ ⟨flag,eff,low,free,outside⟩
  exact ⟨outside,eff,flag.1,flag.2.1,low,free,flag.2.2.2⟩

end DimensionGrowth
