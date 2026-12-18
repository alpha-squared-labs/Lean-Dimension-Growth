/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NinePositiveGlobalCases
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagOrdinaryAverage
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagProjectiveBox

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NinePositivePrimeRows
public import DimensionGrowth.Sharp.NineFlag
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneSpanQuotient
import Mathlib.Tactic

/-! Exact endpoint. Adapted from NinePositivePrimeRows. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpFlag

theorem integralNine (table : WideTable) (opposite : Claim.fullOppositeRows)
    (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) (A : ℝ) (unit : 1 ≤ A) :
    ∃ R≥(1:ℝ),∃ c>(0:ℝ),∃ B₀ : ℝ,∀ B≥B₀,2≤B →
      ∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)),PositiveFlagBox F H 9 B A →
        let g := map (algebraMap (𝓞 K) K) F
        ¬ninePositiveGlobalCase g → shortFree g (R*B) → CardBound (zeroBox g B) (c*B^((n:ℝ)-2+0)) := by
  obtain ⟨Cₗ,b,p,d,B₀,certificate⟩ := table K n hn A unit
  obtain ⟨W,hw,ordinary⟩ := combine opposite budget K n 9 b hn (by decide) (by omega) Cₗ
  obtain ⟨C,B₂,hC,primes⟩ := vertexPrime K n hn A W unit hw (max p 3) d
  obtain ⟨B₃,smallPrime⟩ := positiveFlag_smallPrime K n A
  obtain ⟨c,pc,B₄,count⟩ := ordinary A C unit hC
  obtain ⟨e,_,short⟩ := shortBox K n hn A C hC
  refine ⟨A,unit,max c e,pc.trans_le (le_max_left ..),max (max B₀ B₂) (max B₃ B₄),?_⟩
  intro B high two F H data g outside free
  obtain ⟨⟨h₀,h₂⟩,h₃,h₄⟩ := by simpa only [max_le_iff] using high
  let E := sectionVertexSpace g H
  have bp : 0≤B := by linarith
  have power := Real.rpow_nonneg bp ((n:ℝ)-2+0)
  obtain ⟨t,nt,height,keep⟩ := certificate B h₀ two F H data outside
  obtain ⟨I,small,degreeOne,poly⟩ := smallPrime B h₃ F data.geo data.coeff
  obtain ⟨J,large,neq,avoid,shifts,retained,geometry,vertex⟩ :=
    primes F H B h₂ data.geo (data.rank ▸ (by decide : 8≤9)) data.cod data.coeff data.invariant.1
      ((le_max_left ..).trans data.heights) ((le_max_right ..).trans data.heights) data.positiveFlag I small t nt height
  rcases shifts with ⟨S,inE,dim,last⟩|hits
  · have none : shortFree g B := fun v hv ↦ free v
      ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans (le_mul_of_one_le_left bp unit)⟩
    exact (short 9 B F H two data none S inE dim last).weaken (mul_le_mul_of_nonneg_right (le_max_right ..) power)
  have shrink {z : ℕ} (le : z ≤ max p 3) : positiveFlagReductionAt F H z J := by
    intro k _ φ res
    have good := retained k φ res
    exact ⟨le.trans_lt good.1,good.2⟩
  let joint : PrimeBox F H B A W C Cₗ b 3 I J :=
    ⟨small,degreeOne,poly,large,neq,hits,shrink (le_max_right ..),geometry,vertex,
      keep J large avoid (shrink (le_max_left ..)) geometry vertex⟩
  exact (count B h₄ two F H data free I J joint).weaken (mul_le_mul_of_nonneg_right (le_max_left ..) power)

theorem nineFree (table : WideTable) (opposite : Claim.fullOppositeRows)
    (budget : Claim.arithmeticDisplacementBudget)
    (flags : Claim.descendedQuadricFlag) (det : Claim.hessianFlagHeight)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) :
    ∃ M ≥ (1:ℝ), sharp K n (fun F B ↦
      (effective F = 9 ∧ singularCodim F 3 ∧ quadricSpan F ∧ ¬spanCase F 4) ∧ 8 ≤ effective F ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B)) := by
  obtain ⟨a,ha,rest⟩ := projectiveFamily flags K n 9 (by decide) (by omega)
    (fun F ↦ ¬ninePositiveGlobalCase F)
    (fun u F h ↦ mt (ninePositiveGlobalCase_unitScale u F).mp h)
    (integralNine table opposite budget K n hn)
  obtain ⟨b,hb,nondeg⟩ := singleOutput det K n hn
  obtain ⟨c,hc,zeros⟩ := Result.sharpZeroOutput K n hn
  let M := max a (max b c)
  refine ⟨M,ha.trans (le_max_left ..),?_⟩
  obtain ⟨t,ht,count⟩ := SharpHeavy.join zeros (SharpHeavy.join nondeg rest)
  refine ⟨t,ht,?_⟩
  rintro F geo B big ⟨⟨rank,cod,span,no⟩,_,low,free⟩
  have shrink {r : ℝ} (le : r ≤ M) : shortFree F (r*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right le (by linarith))⟩
  apply count F geo B big
  by_cases hit : ninePositiveGlobalCase F
  · rcases hit with power|⟨rk,output⟩
    · exact (no power).elim
    · exact Or.inr (Or.inl ⟨rank,cod,low,shrink ((le_max_left ..).trans (le_max_right ..)),rk,output⟩)
  obtain ⟨H,_,_,_,components,S,A,R,size,rk,flag⟩ := flags.1 K n F geo (by omega) cod span
  by_cases zero : S ≤ sectionVertexSpace (geometric F) (baseSpace H)
  · exact Or.inl ⟨cod,low,shrink ((le_max_right ..).trans (le_max_right ..)),H,A,S,R,flag,size,rk,zero⟩
  exact Or.inr (Or.inr ⟨hit,rank,cod,span,low,shrink (le_max_left ..),H,components,A,S,R,flag,size,rk,
    (normalFlag_positiveOutput_iff flag.2.1).mp zero⟩)

end DimensionGrowth.SharpFlag
