/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagBoxCorrelation
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagPrimeRows
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleShiftGrid
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.OrdinaryOpenCutoff
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! The ordinary shifts in the quadric-span count in effective rank at least ten. Both scalar
estimates, the rank stratum used for deleting endpoints, and the integral cutoff concern the same
reduction of the original cubic. -/

public noncomputable section
open Module NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Uniformly in the integral equation and the pair of primes, the
ordinary shifts have normalized mean at most a constant times
`B^(n-16/5)`. The exceptional shifts are measured in the original
coordinates, including all vertex directions. -/
theorem positiveFlag_ordinaryAverages (opposite : Claim.fullOppositeRows)
    (budget : Claim.arithmeticDisplacementBudget) (K : Type) [Field K] [NumberField K]
    (n s b : ℕ) (large : 9 ≤ s) (fit : s ≤ n) (Cₗ : ℝ) :
    ∃ W ≥ (1:ℝ), ∃ U ≥ (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, 2 ≤ B →
      ∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)) (A C : ℝ), PositiveFlagBox F H s B A →
        ∀ (I J : Ideal (𝓞 K)) (p : PositiveFlagPrimeBox F H B A W C Cₗ b 3 I J),
          ∀ δ ≥ (0:ℝ), positiveFlagOffVertexAverage F H I J B W U δ b p.large := by
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨u,w,W,_,hW,realWeight,cut⟩ := integralBasisCutoff basis
  obtain ⟨d,c,rows⟩ := positiveFlag_primeRows opposite n s large
  obtain ⟨a,oneA,B₁,grid⟩ := fifthScaleShiftGrid K n c
  let M := max 0 Cₗ + 2
  have hM : 1 ≤ M := by dsimp only [M]; linarith [le_max_left 0 Cₗ]
  obtain ⟨U,B₂,hU,average⟩ := fifthScale_ordinaryOpenCutoff budget K n b d (by omega)
    basis u w realWeight W a M hW (zero_le_one.trans oneA) hM
  refine ⟨W,hW,U,hU,max B₁ B₂,?_⟩
  intro B high two F H A C data I J p δ loss
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp high
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let : J.IsMaximal := p.large.2.1.isMaximal p.large.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient p.large.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  let k := 𝓞 K ⧸ J
  let φ := Ideal.Quotient.mk J
  let r := (algebraMap k (Alg k)).comp φ
  let red := fun x : Vec (𝓞 K) n ↦ φ ∘ x
  let G := map φ F
  let E := sectionVertexSpace (map (algebraMap (𝓞 K) K) F) H
  let V := integralPlaneReduction E r
  let T := {h : Vec (Alg k) n | h∉V ∧ (hessian (geometric G) h).rank≤2}
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nontriv : ψ≠1 := by
    simpa only [AddChar.mulShift_one] using
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  obtain ⟨member,complexityT,codimT,O,adm,nonopp,full⟩ :=
    rows K F H B A W C Cₗ b I J data p k φ Ideal.mk_ker ψ nontriv
  obtain ⟨allShifts,strata⟩ := grid B h₁ I J p.small p.large p.distinct
  have lowShifts := strata T 5 complexityT codimT
  let t := B^((finrank ℚ K:ℝ)⁻¹)
  have ht : 0<t := Real.rpow_pos_of_pos bp _
  have volume : t^(finrank ℚ K)=B := Real.rpow_inv_natCast_pow bp.le finrank_pos.ne'
  obtain ⟨finite,inner,outer⟩ := cut n t ht
  rw [volume] at inner outer
  have hom : G.IsHomogeneous 3 := (IsHomogeneous.of_map RingOfIntegers.coe_injective data.geo.1).map _
  obtain ⟨f,samples,support,_,ordinary⟩ := average B h₂ t ht volume finite outer I J p.small p.large
    p.distinct ψ nontriv F hom (integralPlaneReduction H r) O adm
  refine ⟨O,adm,cutoffProduct basis u t,f,cutoffProduct_unit basis (fun z ↦ (realWeight z).2) t,
    samples,fun x hx ↦ ?_,support,?_⟩
  · rw [samples,show cutoffProduct basis u t x=1 from inner x hx,one_mul]
  intro D subset off
  have outside (h) (hit : h∈D) : ¬geomGrid (V:Set _) (red h) := fun mem ↦ off h hit ((member h).mpr mem)
  let rank := fun h ↦ (hessian (geometric G) (extendVec (algebraMap k (Alg k)) (red h))).rank
  let L := B^(1/5:ℝ)
  have total : (D.card:ℝ) ≤ a*L^n := by
    simpa only [Set.ncard_coe_finset] using (allShifts.subset subset).2
  have lowSub : ((D.filter fun h ↦ rank h ≤ 2):Set _) ⊆
      {h ∈ shiftPool n I B | geomGrid T (red h)} := by
    intro h hit
    obtain ⟨mem,small⟩ := Finset.mem_filter.mp hit
    exact ⟨subset mem,outside h mem,small⟩
  have few : ((D.filter fun h ↦ rank h≤2).card:ℝ) ≤ a*L^(n-5) := by
    simpa only [Set.ncard_coe_finset] using (lowShifts.subset lowSub).2
  have width (h) (hit : h∈D) (i) : h i∈I ∧ integralWidth (h i:K) (M*B) := by
    have mem := subset hit
    exact ⟨mem.1 i,mem.2.1 i,fun v ↦ (mem.2.2 i v).trans (le_mul_of_one_le_left bp.le hM)⟩
  have corr := ordinary (V:Set _) D width outside total few Cₗ 2 (by norm_num [M]) nonopp full
  exact corr.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le bo (le_add_of_nonneg_right loss)) hU)

/-- The projective conclusion of `Claim.largeQuadricSpan` over each fixed number field, from the
local rows, common-prime selection, differencing and the geometric premises. -/
theorem largeQuadricSpan_of_scalarRows (ind : Claim.fixedFamilyInduction)
    (strong : Claim.strongCoefficientCutoff) (flags : Claim.descendedQuadricFlag)
    (sectionBound : Claim.invariantVertexSmallHeight) (select : Claim.onePrimeForShifts)
    (rows : Claim.quadricLocalRows) (pair : Claim.twoShortDirections)
    (opposite : Claim.fullOppositeRows) (budget : Claim.arithmeticDisplacementBudget) : Claim.largeQuadricSpan := by
  apply largeQuadricSpan_of_offVertexAverages ind strong flags sectionBound select rows pair
  intro K _ _ n s hs fit A _ Cₗ b
  obtain ⟨W,hW,U,hU,B₀,bound⟩ := positiveFlag_ordinaryAverages opposite budget K n s b (by omega) fit Cₗ
  exact ⟨W,hW,3,fun C _ ↦ ⟨1,le_rfl,fun δ pos ↦ ⟨U,hU,B₀,fun B large two F H data _ I J p ↦
    bound B large two F H A C data I J p δ pos.le⟩⟩⟩

end DimensionGrowth
