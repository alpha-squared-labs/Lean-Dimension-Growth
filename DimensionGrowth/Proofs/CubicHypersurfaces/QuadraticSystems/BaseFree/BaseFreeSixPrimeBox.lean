/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixPrimeInput
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixLocal
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixDiagonal
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleFiniteCorrelation
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleDifference
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables
import DimensionGrowth.Proofs.Fourier.ScalarDilation.CenteredScalarPieces
import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.MaskedTensorCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockCentering
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! Both prime ideals refer to the same integral cubic. The original
short differences have relative width at most B, so their only member
reducing to zero at the large prime is zero itself. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical SchwartzMap
namespace DimensionGrowth

private theorem nonzeroShift_mod_large {K : Type} [Field K] [NumberField K] {n : ℕ}
    {B : ℝ} (bp : 0≤B) {Q : Ideal (𝓞 K)} (large : B<(Q.absNorm:ℝ))
    {h : Vec (𝓞 K) n} (nz : h≠0) (width : ∀ i, integralWidth (h i:K) B) :
    (Ideal.Quotient.mk Q) ∘ h≠0 := by
  intro reduced
  apply nz
  funext i
  by_contra ne
  have nonzero : h i≠0 := ne
  have pos : 0<(Ideal.span {h i}).absNorm := Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp nonzero))
  have inside : h i∈Q := Ideal.Quotient.eq_zero_iff_mem.mp (congrFun reduced i)
  have lower : (Q.absNorm:ℝ)≤(Ideal.span {h i}).absNorm := by
    exact_mod_cast Nat.le_of_dvd pos (Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr inside)))
  exact large.not_ge (lower.trans (norm_le_relativeWidth bp (h i) (width i)))

/-- The sharp integral box estimate at a prescribed good pair of prime
ideals for the count for six base-free quaternary quadrics. All constants precede the primes and the
coefficients of the original cubic. -/
theorem baseFreeSix_goodPrimeBox (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] : baseFreeSixPrimeBox K := by
  let b := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨C,c,d,cp,rows⟩ := baseFreeSix_scalarRows
  obtain ⟨u,w,M,_,mo,hw,cut⟩ := integralBasisCutoff b
  let A := max 1 (C+2)
  have ao : 1≤A := le_max_left ..
  obtain ⟨a,B₁,ap,average⟩ := fifthScaleFiniteCutoffAverage budget K 10 (c+d) b u w
    (fun z ↦ (hw z).1) A ao
  obtain ⟨v,vo,B₂,diff⟩ := fifthScaleDifference_inShiftPool K 10 b M mo
  obtain ⟨D₀,dp,diagonal⟩ := baseFreeSix_diagonal b u w hw M mo
  obtain ⟨s,sp,recover⟩ := smoothBlock_zeroBox_from_centered K 10 M mo
  refine ⟨Real.sqrt (v*(a+D₀))+s,add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) sp,max 2 (max B₁ B₂),?_⟩
  intro B high P Q small big distinct
  let : P.IsMaximal := small.2.1.isMaximal small.1
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ Q)
  intro F hom nz char geom
  have two := (le_max_left ..).trans high
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have qb : B<(Q.absNorm:ℝ) := calc
    B = B^(1:ℝ) := (Real.rpow_one B).symm
    _ < B^(6/5:ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    _ ≤ _ := big.2.2.1
  let k := 𝓞 K ⧸ Q
  let red := Ideal.Quotient.mk Q
  let G := map red F
  have pc : 3<ringChar k := char
  let : NeZero (2:k) := ⟨fun zero ↦ (by omega : ¬ringChar k≤2)
    (Nat.le_of_dvd (by decide) ((ringChar.spec k 2).mp (by simpa using zero)))⟩
  let : NeZero (3:k) := ⟨fun zero ↦ pc.not_ge
    (Nat.le_of_dvd (by decide) ((ringChar.spec k 3).mp (by simpa using zero)))⟩
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nt : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  obtain ⟨first,second⟩ := rows k G ψ (hom.map _) geom nt (by omega)
  have table := (fitsFifth_add cp.le (by norm_num) first second).monoConstant (le_max_right 1 (C+2))
  let t := B^((finrank ℚ K:ℝ)⁻¹)
  let L := B^(1/5:ℝ)
  have ht : 0<t := Real.rpow_pos_of_pos bp _
  have vol : t^finrank ℚ K=B := Real.rpow_inv_natCast_pow bp.le finrank_pos.ne'
  let W := cutoffProduct (m:=10) b u t
  obtain ⟨finite,major,out⟩ := cut 10 t ht
  rw [vol] at major out
  have outer (x) (hit : W x≠0) := out x hit
  have h₁ := (le_max_left B₁ B₂).trans ((le_max_right ..).trans high)
  have h₂ := (le_max_right B₁ B₂).trans ((le_max_right ..).trans high)
  obtain ⟨f,rep,physical⟩ := average B h₁ t ht vol finite P Q small big distinct ψ nt (centeredReal G)
  have val (x) : f x=W x*centeredReal G (red ∘ x) := rep x
  have supp (x) (hit : x∈f.support) := outer x (left_ne_zero_of_mul ((val x) ▸ Finsupp.mem_support_iff.mp hit))
  obtain ⟨D,zero,pool,difference⟩ := diff B h₂ P small
  let H := D.erase 0
  have shifts (h) (hh : h∈H) (i) : h i∈P ∧ integralWidth (h i:K) (A*B) := by
    have p := pool (Finset.mem_erase.mp hh).2
    exact ⟨p.1 i,p.2.1 i,fun z ↦ (p.2.2 i z).trans (le_mul_of_one_le_left bp.le ao)⟩
  have away (h) (hh : h∈H) : red ∘ h≠0 := by
    obtain ⟨ne,hd⟩ := Finset.mem_erase.mp hh
    have p := pool hd
    exact nonzeroShift_mod_large bp.le qb ne (fun i ↦ ⟨p.2.1 i,p.2.2 i⟩)
  have off := physical H shifts _ table (fun h hh l ↦ by
    have frontEq (x y : Vec k 10) : front (Fin.append x y)=x := funext (Fin.append_left x y)
    have backEq (x y : Vec k 10) : back (Fin.append x y)=y := funext (Fin.append_right x y)
    change ‖correlationFT ψ (fun y ↦ (centeredReal G y:ℂ)) (red ∘ h) l‖≤_
    simp only [centeredReal_coe,frontEq,backEq]
    change ‖correlationFT ψ (centered G Set.univ) (red ∘ h) l‖≤‖_ + if red ∘ h=0 then 0 else _‖
    rw [ite_eq_right (away h hh),centeredCorrelation_scalarSplit ψ nt])
  have diag := diagonal Q big.1 B t ht bo qb.le big.2.2.2 vol ψ G nt geom outer f val
  have qw : Q∈primeDyad K (B^(1+1/5:ℝ)) := by norm_num; exact big
  have pw : P∈primeDyad K (B^(1-1/5:ℝ)) := by norm_num; exact small
  have cost := vertexDiagonal_exponent (n:=10) (s:=10) bo qw.2.2.1 (show 2≤(10:ℝ)*(1/5) by norm_num)
  have on : |finiteShiftPair f f 0|/L^10≤D₀*B^((10:ℝ)-16/5) := calc
    _ ≤ (D₀*B^10/(Q.absNorm:ℝ))/L^10 := div_le_div_of_nonneg_right
          ((correlation_le_diagonal f 0).trans diag) (pow_nonneg (Real.rpow_nonneg bp.le _) _)
    _ = D₀*(B^10/((Q.absNorm:ℝ)*L^10)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by convert cost using 1; norm_num) dp
  have avg : (∑ h∈D,|finiteShiftPair f f h|)/L^10≤(a+D₀)*B^((10:ℝ)-16/5+2*0) := by
    rw [←Finset.sum_erase_add _ _ zero,add_div,add_mul,mul_zero,add_zero]
    exact add_le_add off on
  have degree := (hom.map (Ideal.Quotient.mk P)).totalDegree_le
  have ebound := fifthScaleDifference_count (η:=0) bp (zero_le_one.trans vo) (add_nonneg ap dp)
    (difference F f nz degree supp) avg
  have repr (x) : f x=W x*integralCentered F Q x :=
    (val x).trans (congrArg (W x*·) (centeredReal_integralReduction Q F x))
  apply (recover B bo (1/5) (by norm_num) P Q pw qw F nz degree W f
    (fun x ↦ cutoffProduct_unit b (fun z ↦ (hw z).2) t x) repr major supp).weaken
  rw [add_mul]
  exact add_le_add (by norm_num only [Nat.cast_ofNat,add_zero] at ebound ⊢; exact ebound) le_rfl

end DimensionGrowth
