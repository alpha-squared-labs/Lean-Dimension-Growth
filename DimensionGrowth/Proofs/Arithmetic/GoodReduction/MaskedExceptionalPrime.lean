/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftEstimates
public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ExceptionalShiftPrime
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! An high-rank quadric-span shift prime carrying the additional raw count for the
physical cutoff. Both its geometric and arithmetic data refer to this prime. -/

public noncomputable section
open NumberField Filter
namespace DimensionGrowth

/-- For arbitrary fixed support dilation W the same prime retains the
certificate, the genuine two-prime alternatives and the raw widened diagonal. -/
theorem onePrimeForShifts_withRawCounts_of_exactCounts (exactCounts : ShiftExactCubicCounts) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 4 ≤ n) (A W : ℝ) (hA : 1 ≤ A) (hw : 1 ≤ W) (T : ℝ) :
    ∃ C B₀ : ℝ, 1 ≤ C ∧ ∀ (F : Poly (𝓞 K) n) (D : Submodule K (Vec K n)) (B : ℝ),
      B₀ ≤ B → let f := MvPolynomial.map (algebraMap (𝓞 K) K) F
      geoForm 3 f → planeHeight D ≤ A*B^A → largeCoefficients f (A*B^(19/25:ℝ)) →
      let Q := B^(6/5:ℝ)
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ t : 𝓞 K, t ≠ 0 → ((Ideal.span {t}).absNorm:ℝ) ≤ B^T →
        ∃ J ∈ primeDyad K Q, J ≠ I ∧ t ∉ J ∧
          (∀ (k : Type) [Field k] (φ : 𝓞 K →+* k), RingHom.ker φ=J → geoForm 3 (MvPolynomial.map φ F)) ∧
          CardBound {x∈physicalShiftBox K n (W*B) | MvPolynomial.eval x F∈J} (C*B^n*Real.log Q/Q) ∧
          shiftPrimeEstimates F D B A C I J := by
  let U := max W ((2:ℝ)^Module.finrank ℚ K)
  have wu : W≤U := le_max_left ..
  have outer : (2:ℝ)^Module.finrank ℚ K≤U := le_max_right ..
  let M := ((Real.exp 1)^Fintype.card (InfinitePlace K))^n
  let s := ((3:ℝ)^Module.finrank ℚ K*U)^n
  obtain ⟨c,B₁,_,choosePrime⟩ := shiftPrime_rawCounts_of_exactCounts exactCounts K n hn A U hA (hw.trans wu) T
  obtain ⟨B₄,logRoom⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5))).eventually_ge_atTop 1)
  obtain ⟨d,hd,divide⟩ := shiftPool_truePlane K n
  obtain ⟨B₂,nonvertex⟩ := shiftPool_nonvertex K n A hA
  obtain ⟨k,hk,B₃,estimate⟩ := shiftProperCorrelation_bound K n (by omega)
  let m := max c d
  let C := max (max m (m*k)) (M^2*(c+s))
  have mid : max m (m*k)≤C := le_max_left ..
  have cm : c ≤ m := le_max_left ..
  have dm : d ≤ m := le_max_right ..
  have mC : m ≤ C := (le_max_left ..).trans mid
  refine ⟨C,max (max (max 2 B₁) (max B₂ B₃)) B₄,hd.trans (dm.trans mC),?_⟩
  intro F D B high f geo height coeff Q I inI t nt size
  let L := B^(1/5:ℝ)
  obtain ⟨high₁,h₄⟩ := max_le_iff.mp high
  obtain ⟨⟨big,h₁⟩,h₂,h₃⟩ := (max_le_iff.mp high₁).imp max_le_iff.mp max_le_iff.mp
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have lp : 0 < L := Real.rpow_pos_of_pos bp _
  have qo : 1 ≤ Q := Real.one_le_rpow bo (by norm_num)
  have qp := zero_lt_one.trans_le qo
  have logQ := Real.log_nonneg qo
  obtain ⟨J,inJ,distinct,avoid,reduction,falseCount,raw⟩ :=
    choosePrime B h₁ D F height geo coeff I inI t nt size
  have falseM := falseCount.weaken (show c*L^n*Real.log Q/Q ≤ m*L^n*Real.log Q/Q by gcongr)
  have cC := cm.trans mC
  have smaller {a : ℝ} (le : a≤U) {x : Vec (𝓞 K) n} (box : (fun i ↦ (x i:K))∈integralBox K n (a*B)) :
      (fun i ↦ (x i:K))∈integralBox K n (U*B) :=
    ⟨box.1,fun i p ↦ (box.2 i p).trans (mul_le_mul_of_nonneg_right le bp.le)⟩
  have smallerSet : {x∈physicalShiftBox K n (W*B) | MvPolynomial.eval x F∈J} ⊆
      {x∈physicalShiftBox K n (U*B) | MvPolynomial.eval x F∈J} := by
    rintro x ⟨box,mem⟩
    exact ⟨smaller wu box,mem⟩
  have rawW : CardBound {x∈physicalShiftBox K n (W*B) | MvPolynomial.eval x F∈J} (C*B^n*Real.log Q/Q) :=
    (raw.subset smallerSet).weaken (by gcongr)
  obtain ⟨S,cover,diag⟩ := physicalShift_diagonalGrid F J bo (hw.trans wu) qo (logRoom B h₄) inJ.2.2.1 raw
  have canonical := shiftDiagonal_boxEstimate F J bp S (fun x hx ↦ cover x (smaller outer hx))
  have diagonal : |corr F J B 0| ≤ C*B^n*Real.log Q/Q := by
    refine canonical.trans ((mul_le_mul_of_nonneg_left diag (sq_nonneg M)).trans ?_)
    calc _ = (M^2*(c+s))*B^n*Real.log Q/Q := by dsimp only [s]; ring
         _ ≤ _ := by gcongr; exact le_max_right ..
  refine ⟨J,inJ,distinct,avoid,reduction,rawW,falseM.weaken (by gcongr),diagonal,?_⟩
  rcases divide B bo I inI D with ⟨U,sub,rank,pair,mixed,second⟩ | actual
  · left
    have dC := dm.trans mC
    exact ⟨U,sub,rank,pair.trans (by gcongr),mixed.trans (by gcongr),second.trans (by gcongr)⟩
  · right
    have actualM := actual.weaken (show d*L ≤ m*L by gcongr)
    refine ⟨actualM.weaken (by gcongr),fun free ↦ ?_⟩
    let : J.IsMaximal := inJ.2.1.isMaximal inJ.1
    let := Ideal.Quotient.field J
    have good := reduction (𝓞 K ⧸ J) (Ideal.Quotient.mk J) Ideal.mk_ker
    have single (h) (pool : h ∈ shiftPool (K := K) n I B) (nz : h ≠ 0) :=
      estimate B h₃ J inJ F h good (nonvertex B h₂ F geo.1 coeff free I inI J inJ distinct h pool nz)
    exact (shiftExceptional_mass bp lp qp hk.le I J F D actualM falseM single).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_right ..).trans mid) (Real.rpow_nonneg bp.le _))
        (add_nonneg (Real.rpow_nonneg lp.le _) (div_nonneg logQ qp.le))

theorem onePrimeForShifts_withRawCounts (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 4 ≤ n) (A W : ℝ) (hA : 1 ≤ A) (hw : 1 ≤ W) (T : ℝ) :
    ∃ C B₀ : ℝ, 1 ≤ C ∧ ∀ (F : Poly (𝓞 K) n) (D : Submodule K (Vec K n)) (B : ℝ),
      B₀ ≤ B → let f := MvPolynomial.map (algebraMap (𝓞 K) K) F
      geoForm 3 f → planeHeight D ≤ A*B^A → largeCoefficients f (A*B^(19/25:ℝ)) →
      let Q := B^(6/5:ℝ)
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ t : 𝓞 K, t ≠ 0 → ((Ideal.span {t}).absNorm:ℝ) ≤ B^T →
        ∃ J ∈ primeDyad K Q, J ≠ I ∧ t ∉ J ∧
          (∀ (k : Type) [Field k] (φ : 𝓞 K →+* k), RingHom.ker φ=J → geoForm 3 (MvPolynomial.map φ F)) ∧
          CardBound {x∈physicalShiftBox K n (W*B) | MvPolynomial.eval x F∈J} (C*B^n*Real.log Q/Q) ∧
          shiftPrimeEstimates F D B A C I J :=
  onePrimeForShifts_withRawCounts_of_exactCounts (shiftExactCubicCounts_of_published pub) K n hn A W hA hw T

/-- The strengthened `Claim.onePrimeForShifts` includes the unweighted count on every
prescribed support dilation at the selected original prime. -/
theorem onePrimeForShifts_of_counting (pub : Claim.publishedCounting) : Claim.onePrimeForShifts :=
  onePrimeForShifts_withRawCounts pub

end DimensionGrowth
