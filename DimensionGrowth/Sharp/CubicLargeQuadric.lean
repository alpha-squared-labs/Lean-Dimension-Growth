/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanInduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.ZeroOutputInvariantSpaces
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPositiveOutputReduction
public import DimensionGrowth.Sharp.FlagBound
public import DimensionGrowth.Sharp.FlagProjective
public import DimensionGrowth.Sharp.StableInduction
import DimensionGrowth.Results
import Mathlib.Tactic

/-! Exact endpoint. Adapted from QuadricPositiveOutputReduction. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth
open SharpFlag SharpEight SharpHeavy

def Claim.sharpFlagAverage : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n s b : ℕ) (_hn : 10 ≤ n) (_hs : 9 ≤ s) (_fit : s ≤ n)
    (Cₗ : ℝ), ∃ W ≥ (1:ℝ), ∀ A C : ℝ, 1≤A → 1≤C →
    ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, 2 ≤ B →
      ∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)), PositiveFlagBox F H s B A →
        let g := map (algebraMap (𝓞 K) K) F
        shortFree g (A*B) → ∀ (I J : Ideal (𝓞 K)), PrimeBox F H B A W C Cₗ b 3 I J →
          CardBound (zeroBox g B) (c*B^((n:ℝ)-2+0))

theorem Result.sharpFlagAverage : Claim.sharpFlagAverage :=
  SharpFlag.combine Result.oppositeShifts.2 Result.displacementBudget.2

theorem SharpFlag.largeBox (K : Type) [Field K] [NumberField K] (n s : ℕ) (hs : 10 ≤ s)
    (fit : s ≤ n) (A : ℝ) (hA : 1 ≤ A) :
    ∃ R ≥ (1:ℝ), ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, 2 ≤ B →
      ∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)), PositiveFlagBox F H s B A →
        let g := map (algebraMap (𝓞 K) K) F
        shortFree g (R*B) → CardBound (zeroBox g B) (c*B^((n:ℝ)-2+0)) := by
  obtain ⟨Cₗ,b,p,localRows⟩ := positiveFlagLocalRows_of_rank Result.quadricLocalRows n s hs
  obtain ⟨W,outer,choose⟩ := Result.sharpFlagAverage K n s b (hs.trans fit) (by omega) fit Cₗ
  obtain ⟨C,B₁,hC,primes⟩ := vertexPrime K n (hs.trans fit) A W hA outer (max p 3) 0
  obtain ⟨B₂,smallPrime⟩ := positiveFlag_smallPrime K n A
  obtain ⟨c,cp,B₃,count⟩ := choose A C hA hC
  obtain ⟨d,_,short⟩ := shortBox K n (hs.trans fit) A C hC
  refine ⟨A,hA,max c d,cp.trans_le (le_max_left ..),max (max B₁ B₂) B₃,?_⟩
  intro B high two F H data g free
  obtain ⟨big,h₃⟩ := max_le_iff.mp high
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp big
  obtain ⟨I,small,degreeOne,poly⟩ := smallPrime B h₂ F data.geo data.coeff
  let E := sectionVertexSpace g H
  obtain ⟨J,large,neq,_,shift,retain,geometry,vertex⟩ := primes F H B h₁ data.geo
    (data.rank ▸ (by omega : 8 ≤ s)) data.cod data.coeff data.invariant.1
    ((le_max_left ..).trans data.heights) ((le_max_right ..).trans data.heights) data.positiveFlag
    I small 1 one_ne_zero (by simp)
  have keep {q : ℕ} (le : q ≤ max p 3) : positiveFlagReductionAt F H q J := by
    intro k _ φ res
    obtain ⟨char,rest⟩ := retain k φ res
    exact ⟨le.trans_lt char,rest⟩
  have power := Real.rpow_nonneg (show 0 ≤ B by linarith) ((n:ℝ)-2+0)
  rcases shift with ⟨U,sub,dim,width⟩ | hits
  · have inc : B ≤ A*B := le_mul_of_one_le_left (by linarith) hA
    have none : shortFree g B := fun v hv ↦ free v ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans inc⟩
    exact (short s B F H two data none U sub dim width).weaken (mul_le_mul_of_nonneg_right (le_max_right ..) power)
  · have table := localRows K F H J data.rank (keep (le_max_left ..)) geometry vertex
    exact (count B h₃ two F H data free I J
      ⟨small,degreeOne,poly,large,neq,hits,keep (le_max_right ..),geometry,vertex,table⟩).weaken
        (mul_le_mul_of_nonneg_right (le_max_left ..) power)

theorem SharpFlag.fixed (K : Type) [Field K] [NumberField K] (s : ℕ) (hs : 10 ≤ s) :
    ∀ n ≥ 9, sharp K n (fun F _ ↦ effective F=s ∧ singularCodim F 3 ∧ quadricSpan F) := by
  let P := fun n (F : Poly K n) ↦ effective F=s ∧ singularCodim F 3 ∧ quadricSpan F
  refine SharpFamily.induction K P ?_ ?_
  · rintro n m F G L sur geo eq ⟨rk,cod,quad⟩
    obtain ⟨sg,q⟩ := surjectiveQuotient_singularGeometry L sur geo eq
    exact ⟨(surjectiveQuotient_effective L sur eq).symm.trans rk,(sg 3).mp cod,q.mp quad⟩
  intro n hn
  by_cases fit : s ≤ n
  · have pos := projective Result.descendedQuadricFlag K n s hs fit (largeBox K n s hs fit)
    obtain ⟨M,hm,points⟩ := both Result.descendedQuadricFlag K n hn (·=s) (by omega) pos
    refine ⟨M,hm,restrict points ?_⟩
    exact fun _ _ _ h ↦ ⟨h.1.1,h.1.2.1,h.1.2.2,h.2.2⟩
  refine ⟨1,le_rfl,1,one_pos,?_⟩
  rintro F _ _ _ ⟨⟨eq,_,_⟩,_⟩
  exact (fit (eq ▸ effective_le_variables F)).elim

def Claim.cubicLargeQuadric : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 9 ≤ n →
    sharp K n (fun F _ ↦ 10 ≤ effective F ∧ singularCodim F 3 ∧ quadricSpan F)

theorem Result.cubicLargeQuadric : Claim.cubicLargeQuadric := by
  intro K _ _ n hn
  have up (m : ℕ) : sharp K n (fun F _ ↦ 10 ≤ effective F ∧ effective F ≤ m ∧ singularCodim F 3 ∧ quadricSpan F) := by
    induction m with
    | zero =>
      refine ⟨1,zero_lt_one,?_⟩
      rintro F _ _ _ ⟨lo,hi,_⟩
      omega
    | succ m ih =>
      by_cases lo : 10 ≤ m+1
      · apply restrict (join ih (SharpFlag.fixed K _ lo n hn))
        rintro F _ _ ⟨rank,cap,rest⟩
        by_cases prev : effective F ≤ m
        · exact Or.inl ⟨rank,prev,rest⟩
        exact Or.inr ⟨by omega,rest⟩
      apply restrict ih
      rintro F _ _ ⟨rank,cap,rest⟩
      omega
  exact restrict (up n) <| fun F _ _ h ↦ ⟨h.1,effective_le_variables F,h.2⟩

end DimensionGrowth
