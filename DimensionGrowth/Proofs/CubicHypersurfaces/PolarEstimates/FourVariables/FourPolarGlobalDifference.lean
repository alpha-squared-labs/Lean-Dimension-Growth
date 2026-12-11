/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleDifference
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftPrime
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFibreDifferences

/-! Unrestricted differencing on the same small-prime displacement pool
as the five polar rows. This controls the diagonal without changing the
prime used in the correlations. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem fourPolar_globalDifference (difference : Claim.finiteTwoPrimeDifference)
    (K : Type) [Field K] [NumberField K] (n : ℕ)
    (M : ℝ) (m1 : 1 ≤ M) :
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ I ∈ primeDyad K (B^(4/5:ℝ)),
      ∃ D : Finset (Vec (𝓞 K) n), 0 ∈ D ∧ (D : Set _) ⊆ shiftPool n I B ∧
        ∀ f : Vec (𝓞 K) n →₀ ℝ, (∀ x ∈ f.support, x ∈ physicalShiftBox K n (M*B)) →
          |∑ x ∈ f.support, f x|^2 ≤
            C*B^n*((∑ h ∈ D, |∑ x ∈ f.support, f (x+h)*f x|)/(B^(1/5:ℝ))^n) := by
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨c,hc,choose⟩ := arithmeticTwoPrimeDifference_withRadius K n basis M m1
  obtain ⟨_,_,shifts⟩ := choose c hc
  let U := (2:ℝ)^finrank ℚ K*M
  let a := ((3:ℝ)^finrank ℚ K*U)^n
  have pu : 1 ≤ U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) m1
  have ap : 0 < a := pow_pos (mul_pos (by positivity) (zero_lt_one.trans_le pu)) _
  refine ⟨(2*c)^n*a,mul_pos (pow_pos (by linarith) _) ap,c,?_⟩
  intro B large I small
  let : I.IsMaximal := small.2.1.isMaximal small.1
  have bo := hc.trans large
  have bp := zero_lt_one.trans_le bo
  let L := B^(1/5:ℝ)
  have lp : 0 < L := Real.rpow_pos_of_pos bp _
  have pp : (I.absNorm:ℝ)*L ≤ 2*B := calc
    _ ≤ (2*B^(4/5:ℝ))*L := mul_le_mul_of_nonneg_right small.2.2.2 lp.le
    _ = _ := by dsimp only [L]; rw [mul_assoc,←Real.rpow_add bp]; norm_num
  obtain ⟨H,h0,size,diff,_⟩ := shifts I small.1 B L large (Real.one_le_rpow bo (by norm_num)) pp
  let D := H.biUnion fun u ↦ H.image (fun v ↦ u-v)
  have pool : (D : Set _) ⊆ shiftPool n I B := by
    intro h hh
    have loc i := (diff h hh i).2
    have eq : c*(B/c)=B := by have := zero_lt_one.trans_le hc; field_simp
    simp only [eq] at loc
    exact ⟨fun i ↦ (diff h hh i).1,fun i ↦ (loc i).1,fun i ↦ (loc i).2⟩
  have subset (u) (hu : u ∈ H) : u ∈ D :=
    Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_image.mpr ⟨0,h0,sub_zero _⟩⟩
  refine ⟨D,subset 0 h0,pool,?_⟩
  intro f support
  let occ := {x : Vec (𝓞 K) n | ∃ u ∈ H, x+u ∈ f.support}
  let T := ∑ h ∈ D, |∑ x ∈ f.support, f (x+h)*f x|
  let E := ∑ x ∈ f.support, f x
  have cs : (H.card:ℝ)*|E|^2 ≤ (occ.ncard:ℝ)*T := by
    have calcCS := difference K n I f H 0 ⟨0,h0⟩ (fun u hu i ↦ (pool (subset u hu)).1 i)
    simpa only [map_zero,Ideal.zero_mem,Set.ofPred_true,Set.indicator_univ,Set.mem_univ,true_and,
      occ,T,E,D] using calcCS
  have cover : occ ⊆ physicalShiftBox K n (U*B) := by
    rintro x ⟨u,hu,trans⟩
    let cast (z : Vec (𝓞 K) n) := fun i ↦ (z i:K)
    have hsub := (pool (subset u hu)).2
    have ub : cast u ∈ integralBox K n (M*B) :=
      ⟨hsub.1,fun i v ↦ (hsub.2 i v).trans (le_mul_of_one_le_left bp.le m1)⟩
    have diff := integralDifference_mem (zero_le_one.trans (one_le_mul_of_one_le_of_one_le m1 bo))
      (show cast (x+u) ∈ integralBox K n (M*B) from support _ trans) ub
    have sub : cast (x+u)-cast u=cast x := by
      funext i
      change ((x i+u i:𝓞 K):K)-(u i:K)=(x i:K)
      push_cast
      abel
    change cast x ∈ integralBox K n (U*B)
    simpa only [sub,U,mul_assoc] using diff
  have box := physicalShiftBox_bound K n (one_le_mul_of_one_le_of_one_le pu bo)
  have count : (occ.ncard:ℝ) ≤ a*B^n := ((Nat.cast_le.mpr (Set.ncard_le_ncard cover box.1)).trans box.2).trans_eq
    (by dsimp only [a]; rw [←mul_assoc,mul_pow])
  have tp : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  change |E|^2 ≤ ((2*c)^n*a)*B^n*(T/L^n)
  rw [←mul_div_assoc,le_div_iff₀ (pow_pos lp _)]
  calc
    _ ≤ |E|^2*((2*c)^n*H.card) := mul_le_mul_of_nonneg_left size (sq_nonneg _)
    _ = (2*c)^n*((H.card:ℝ)*|E|^2) := by ring
    _ ≤ (2*c)^n*((a*B^n)*T) := mul_le_mul_of_nonneg_left
      (cs.trans (mul_le_mul_of_nonneg_right count tp)) (pow_nonneg (by linarith) _)
    _ = _ := by ring

end DimensionGrowth
