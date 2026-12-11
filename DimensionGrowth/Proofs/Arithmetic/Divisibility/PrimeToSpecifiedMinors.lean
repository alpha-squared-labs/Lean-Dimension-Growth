/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.GoodReductionCertificate
public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.OtherPrimeMatrix
public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.OtherPrimeSum
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The full prime-to-P half of `Claim.otherPrimesGain` for every fixed number field. -/

public noncomputable section
open NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The prime ideal Mertens estimate and the leading-one finite-field
point estimate imply the stated lower bound for the original minor ideal.
The prescribed ideal P need not be good and is always excluded. -/
theorem primeToSpecifiedMinorLower (pr : Claim.primeIdealEstimates) (ff : Claim.finiteFieldHypersurfaceCount) :
    Claim.primeToSpecifiedMinorLower := by
  intro K _ _ r e A η shape hA _hη
  have he : 1 ≤ e := by rcases shape with ⟨_,rfl⟩ | ⟨_,h,_⟩ <;> omega
  obtain ⟨d,certificate⟩ := otherPrime_reductionCertificate K r e he
  obtain ⟨E,D,hE,hD,order⟩ := otherPrime_matrixOrder ff r e shape
  let A' := max A (A*d)
  obtain ⟨C,hC,total⟩ := sum_otherPrime_orders K pr A' D E (hA.trans (le_max_left ..)) hD hE
  refine ⟨C,?_⟩
  intro g B t P hB _ ht het deg f irr size m x rows I nz S V c
  have one : 1 ≤ B := by linarith
  have bp : 0 < B := by linarith
  have box : 2 ≤ B^A := hB.trans (by simpa using Real.rpow_le_rpow_of_exponent_le one hA)
  have bigger := Real.rpow_le_rpow_of_exponent_le (x := B) one (le_max_left A (A*d))
  have bound : (B^A)^d ≤ B^A' := by
    rw [← Real.rpow_mul_natCast bp.le]
    exact Real.rpow_le_rpow_of_exponent_le one (le_max_right ..)
  obtain ⟨⟨a,na,sa,reduction⟩,derivSize⟩ := certificate (B^A) g box deg irr size
  choose j hj using fun i ↦ (rows i).2.1
  let b : Fin m → Integers K := fun i ↦ eval (x i) (pderiv (j i) g)
  have sb (i) : ((Ideal.span {b i}).absNorm:ℝ) ≤ B^A' :=
    (derivSize (x i) (fun z ↦ ⟨(rows i).2.2.1 z,(rows i).2.2.2 z⟩) (j i)).trans bound
  obtain ⟨tpos,rpos,cpos,ccap,rank⟩ := otherPrime_rankBounds shape het
  let l := Real.log (3*B)
  have hl : 1 ≤ l := (by linarith [Real.log_three_gt_d9] : (1:ℝ) ≤ Real.log 3).trans
    (Real.log_le_log (by norm_num) (by linarith))
  have summed := total B t r m c hB tpos rpos (ht.trans bigger) cpos ccap rank
    P I a b na (sa.trans bound) hj sb
  have lower : c*(t:ℝ)^r*Real.log t-C*(t:ℝ)^r*Real.log l ≤ V := by
    apply summed
    intro J nJ maxJ _ other big _
    let : J.IsMaximal := maxJ
    let k := Integers K ⧸ J
    let := Ideal.Quotient.field J
    let := Ring.HasFiniteQuotients.finiteQuotient nJ
    let := Fintype.ofFinite (Integers K ⧸ J)
    let ρ := Ideal.Quotient.mk J
    have card : Fintype.card k = J.absNorm := by
      rw [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard]
    have ker : RingHom.ker ρ = J := Ideal.mk_ker
    obtain ⟨degree,good⟩ := reduction k ρ (fun z ↦ other (Ideal.Quotient.eq_zero_iff_mem.mp z))
    let u := Finset.univ.filter (fun i ↦ b i ∈ J)
    have smooth (i) (hu : i ∉ u) : ∃ k, ρ (eval (x i) (pderiv k g)) ≠ 0 := by
      refine ⟨j i,fun z ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mp z
    have localOrder := order t het k l hl (card ▸ big) ρ (Ideal.Quotient.mk_surjective)
      (ker ▸ nJ) g degree good x (fun i ↦ (rows i).1) u smooth nz
    simpa only [card,ker] using localOrder
  have remaining := mul_nonneg (show 0 ≤ C by linarith)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg t) (r-1)) (zero_le_one.trans hl))
  dsimp only [l] at lower remaining
  linarith only [lower,remaining]

end DimensionGrowth
