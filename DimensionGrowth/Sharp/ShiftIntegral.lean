/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarDiagonal
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarZeroBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarRowAverage

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarIntegralCount
public import DimensionGrowth.Sharp.ShiftRows
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FourPolarIntegralCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpShift

theorem integral (polar : Rows) (diff : Claim.finiteTwoPrimeDifference)
    (K : Type) [Field K] [NumberField K]
    (n b : ℕ) (hn : 10≤n) (eq : n=b+6) (A : ℝ) (ao : 1≤A) (prev : sharpHypersurfaceAt K (n-3) 3) :
    ∃ R > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ F : Poly (𝓞 K) n,
      let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → singularCodim g 4 → n-effective g < b → shortFree g (A*B) →
      largeCoefficients g (A*B^(19/25:ℝ)) → CardBound (zeroBox g B) (R*B^((n:ℝ)-2+0)) := by
  let η : ℝ := 0
  have loss : 0 ≤ η := le_rfl
  obtain ⟨C,B₁,choose⟩ := polar K n b A hn eq ao prev
  let c := max 1 C
  have cp : 0 < c := zero_lt_one.trans_le (le_max_left ..)
  let a := 5*c^2
  have ap : 0 ≤ a := by dsimp only [a]; positivity
  obtain ⟨U,up,B₂,diagonal⟩ := fourPolar_diagonalFromAverages diff K n hn loss ap
  obtain ⟨B₃,nonzero⟩ := fourPolar_smallPrime (K := K) A (zero_le_one.trans ao)
  let M := (2:ℝ)^finrank ℚ K
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨k,ko,B₄,difference⟩ := fifthScaleDifference_inShiftPool K n basis M (one_le_pow₀ (by norm_num))
  obtain ⟨v,vp,recover⟩ := fourPolar_zeroBoxFirstMoment K n
  let R := Real.sqrt (k*(a+U))+v
  refine ⟨max c R,cp.trans_le (le_max_left ..),max (max 1 B₁) (max B₂ (max B₃ B₄)),?_⟩
  intro B high F g geo cod rk free width
  obtain ⟨⟨bo,h₁⟩,h₂,h₃,h₄⟩ := by simpa only [max_le_iff] using high
  have bp := zero_lt_one.trans_le bo
  let L := B^(1/5:ℝ)
  let Y := B^((n:ℝ)-16/5+2*η)
  let Z := B^((n:ℝ)-2+η)
  have yp : 0 ≤ Y := Real.rpow_nonneg bp.le _
  have zp : 0 ≤ Z := Real.rpow_nonneg bp.le _
  rcases choose F B h₁ geo cod rk free width with paid | ⟨I,small,J,large,groups,cover,rows⟩
  · exact paid.weaken (mul_le_mul_of_nonneg_right ((le_max_right 1 C).trans (le_max_left ..)) zp)
  have off (D : Finset (Vec (𝓞 K) n)) (sub : (D : Set _) ⊆ shiftPool n I B) (zero : 0 ∉ D) :
      (∑ h ∈ D, |corr F J B h|)/L^n ≤ a*Y := by
    have table := fourPolarRows_nonzeroAverage F I J bp cp.le groups cover (C:=c) (η:=η)
      (fun i ↦ ⟨(rows i).1.weaken (mul_le_mul_of_nonneg_right (le_max_right ..)
        (Real.rpow_nonneg (Real.rpow_nonneg bp.le _) _)),fun h hh ↦ ((rows i).2 h hh).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg bp.le _))⟩) D sub zero
    exact table.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le bo (by linarith)) ap)
  have diag := diagonal B h₂ I small J large F off
  obtain ⟨D,h0,pool,cs⟩ := difference B h₄ I small
  have full : (∑ h ∈ D, |corr F J B h|)/L^n ≤ (a+U)*Y := by
    rw [←Finset.sum_erase_add _ _ h0,add_div,add_mul]
    exact add_le_add (off _ (fun _ h ↦ pool (Finset.mem_of_mem_erase h)) (Finset.notMem_erase 0 D)) diag
  have nz : F ≠ 0 := fun hz ↦ geo.2.ne_zero (by simp [geometric,g,hz])
  have ng := nonzero B h₃ F nz width I small
  have hom := MvPolynomial.IsHomogeneous.of_map (RingOfIntegers.coe_injective (K := K)) geo.1
  have deg := (hom.map (Ideal.Quotient.mk I)).totalDegree_le
  obtain ⟨f,rep,supp,cor⟩ := fourPolar_finiteWeight F J bo
  have central := cs F f ng deg fun x hx i ↦ ⟨(supp x hx).1 i,(supp x hx).2 i⟩
  simp only [cor] at central
  have main := fifthScaleDifference_count bp (zero_le_one.trans ko) (add_nonneg ap up.le) central full
  have count := recover B bo I J small large F ng deg f rep supp
  apply count.weaken
  calc
    _ ≤ Real.sqrt (k*(a+U))*Z + v*Z := add_le_add main
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo (by linarith)) vp.le)
    _ = R*Z := by dsimp only [R]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) zp

end DimensionGrowth.SharpShift
