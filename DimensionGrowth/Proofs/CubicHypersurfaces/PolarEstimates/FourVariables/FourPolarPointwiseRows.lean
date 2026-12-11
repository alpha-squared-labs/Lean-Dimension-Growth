/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarArithmeticRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarDisplacementStrata
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagPrimeBoxes
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights

/-! The remaining local problem in singular codimension four. The
pointwise correlation must have the exponent of a row whose support
contains the actual displacement. The counts of all four supports
are supplied separately at the very same prime. -/

@[expose] public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- Only a pointwise estimate on each passing displacement is needed.
An additional prime certificate of polynomial norm is permitted. -/
def FourPolarPointwiseRows : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n b : ℕ) (A η : ℝ), 10≤n → n=b+6 → 1≤A → 0<η →
    ∃ U W B₀ : ℝ, ∀ B ≥ B₀, ∀ (F : Poly (𝓞 K) n),
      let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → singularCodim f 4 → n-effective f<b → shortFree f (A*B) →
      largeCoefficients f (A*B^(19/25:ℝ)) →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤B^W ∧
        ∀ (I J : Ideal (𝓞 K)) (_small : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))),
          J.absNorm.Prime → J≠I → z∉J →
          letI : J.IsMaximal := big.2.1.isMaximal big.1
          letI := Ideal.Quotient.field J
          let ρ := Ideal.Quotient.mk J
          let G := map ρ F
          let φ := (algebraMap (𝓞 K ⧸ J) (Alg (𝓞 K ⧸ J))).comp ρ
          geoForm 3 G → polarDisplacementSpecializes (geometric f) (geometric G) →
          effective G=effective f → affineDim (singularCone (geometric G))=affineDim (singularCone (geometric f)) →
          ∀ h∈shiftPool (K:=K) n I B, h≠0 → preservesPolarShift K F h J → 1<(hessian G (ρ ∘ h)).rank →
            ∃ i : Fin 4, (geomGrid (fourPolarGeometricSets (geometric G) b i) (ρ ∘ h) ∨
              h∈fourPolarArithmeticShifts F I J B b φ i) ∧
              |corr F J B h|≤U*B^((n:ℝ)-(![16/5,3,13/5,11/5,2]:Vec ℝ 5) i.castSucc+η)

/-- For each fixed number field the uniform counts of the geometric
parts supply the retained table. The extra prime avoidance test
preserves the singular dimension and effective rank simultaneously. -/
theorem fourPolarLocalTable_of_pointwise (cuts : Claim.codimFourShifts) (pointwise : FourPolarPointwiseRows) :
    FourPolarRetainedTable true := by
  intro K _ _ n b A η hn ambient ao loss
  obtain ⟨U,W,B₁,localBound⟩ := pointwise K n b A η hn ambient ao loss
  obtain ⟨C,hC,B₂,counts⟩ := fourPolarGeometricSets_shiftCount cuts K n b hn ambient
  obtain ⟨B₃,chooseSmall⟩ := positiveFlag_smallPrime K n A
  obtain ⟨u,hu,cap⟩ := constant_times_power_bound A (19/25)
  obtain ⟨d,certificate⟩ := cubicGeometry_reductionCertificate K n
  refine ⟨max C U,W+u*d,max (max B₁ B₂) (max 2 B₃),?_⟩
  intro B high F f L geo cod vertexDim free coeff
  obtain ⟨⟨h₁,h₂⟩,big,h₃⟩ := (max_le_iff.mp high).imp max_le_iff.mp max_le_iff.mp
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have lo : 1≤L := Real.one_le_rpow bo (by norm_num)
  obtain ⟨z,nz,height,estimate⟩ := localBound B h₁ F geo cod vertexDim free coeff
  obtain ⟨I,small,_,_⟩ := chooseSmall B h₃ F geo coeff
  have scale : 2≤B^u := big.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le bo hu)
  have width (j) (hj : j∈F.support) : integralWidth (F.coeff j:K) (B^u) := by
    have mem : j∈f.support := by simpa only [f,support_map_of_injective F RingOfIntegers.coe_injective] using hj
    have atB : integralWidth (F.coeff j:K) (A*B^(19/25:ℝ)) := by simpa only [f,coeff_map] using coeff j mem
    exact ⟨atB.1,fun p ↦ (atB.2 p).trans (cap B big)⟩
  obtain ⟨t,nt,st,keep⟩ := certificate F (B^u) scale
    (IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1).totalDegree_le width
  right
  refine ⟨I,small,z*t,mul_ne_zero nz nt,?_,?_⟩
  · rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,Real.rpow_add bp,Real.rpow_mul_natCast bp.le]
    exact mul_le_mul height st (Nat.cast_nonneg _) (Real.rpow_nonneg bp.le _)
  intro J large prime distinct allowed
  let : J.IsMaximal := large.2.1.isMaximal large.1
  let _ := Ideal.Quotient.field J
  let ρ := Ideal.Quotient.mk J
  let G := map ρ F
  let φ := (algebraMap (𝓞 K ⧸ J) (Alg (𝓞 K ⧸ J))).comp ρ
  change geoForm 3 G → polarDisplacementSpecializes (geometric f) (geometric G) → _
  intro reduced strata
  have preserve := keep (𝓞 K ⧸ J) ρ (fun zero ↦ allowed (J.mul_mem_left z (Ideal.Quotient.eq_zero_iff_mem.mp zero)))
  have active := estimate I J small large prime distinct (fun hit ↦ allowed (J.mul_mem_right t hit))
    reduced strata preserve.1 preserve.2
  let support (i : Fin 4) := {h∈shiftPool (K:=K) n I B |
    geomGrid (fourPolarGeometricSets (geometric G) b i) (ρ ∘ h)}
  let paid := fourPolarArithmeticShifts F I J B b φ
  let amplitude (i : Fin 4) := B^((n:ℝ)-(![16/5,3,13/5,11/5,2]:Vec ℝ 5) i.castSucc+η)
  let groups (i : Fin 4) := {h | (h∈support i ∨ h∈paid i) ∧ |corr F J B h|≤U*amplitude i}
  refine ⟨groups,?_,?_⟩
  · intro h pool nonzero passed rank
    obtain ⟨i,geometricOrPaid,bound⟩ := active h pool nonzero passed rank
    exact ⟨i,geometricOrPaid.imp_left (fun hx ↦ ⟨pool,hx⟩),bound⟩
  intro i
  let j := (![0,1,3,5]:Vec ℕ 4) i
  have size := counts B h₂ I J small large distinct F geo cod vertexDim reduced.2.ne_zero
    (reduced.1.map _).totalDegree_le strata preserve.2 i
  have included : groups i \ paid i ⊆ support i := fun _ hx ↦ hx.1.1.resolve_right hx.2
  have fit : j≤n := by fin_cases i <;> simp [j] <;> omega
  have weight : (j:ℝ)=(![0,1,3,5,6]:Vec ℝ 5) i.castSucc := by fin_cases i <;> norm_num [j,Fin.castSucc]
  constructor
  · apply (size.subset included).weaken
    have compare : L^(n-j)≤L^((n:ℝ)-(j:ℝ)+η) := by
      rw [←Real.rpow_natCast,Nat.cast_sub fit]
      exact Real.rpow_le_rpow_of_exponent_le lo (by linarith)
    rw [←weight]
    exact mul_le_mul (le_max_left ..) compare (pow_nonneg (zero_le_one.trans lo) _)
      ((zero_le_one.trans hC).trans (le_max_left ..))
  · intro h hh
    exact hh.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg bp.le _))

end DimensionGrowth
