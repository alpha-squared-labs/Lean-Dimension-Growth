/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSixPrimeBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseRationalModels
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! From one bounded-norm good-reduction certificate for a rational
finite-base model to both prescribed prime ideals and to the original
relative projective height over every fixed number field. -/

@[expose] public noncomputable section
open MvPolynomial Module NumberField Filter
open scoped Classical
namespace DimensionGrowth

/-- The bounded-norm certificate furnished by the finite set of possible
rational free planes of an integral cubic. -/
def finiteBaseSixReductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) : Prop :=
  ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T → F.IsHomogeneous 3 →
    (∀ d,integralWidth (F.coeff d:K) T) → let G := map (algebraMap (𝓞 K) K) F
    geoForm 3 G → finiteBaseSixResidueFrame G →
    ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧
      ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l), ρ z≠0 → finiteBaseSixResidueFrame (map ρ F)

/-- Both prime ideals avoid the same element. The lower field has a
nonzero equation and the higher field retains its rational normal frame. -/
theorem finiteBaseSix_integralBox (good : Claim.goodReduction)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (cert : finiteBaseSixReductionCertificate K n)
    (primeBox : finiteBaseSixPrimeBox K n) (A : ℝ) (hA : 1≤A) :
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B≥B₀, ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 →
      (∀ d, integralWidth (F.coeff d:K) (B^A)) → let G := map (algebraMap (𝓞 K) K) F
      geoForm 3 G → finiteBaseSixResidueFrame G → CardBound (zeroBox G B) (C*B^((n:ℝ)-2)) := by
  obtain ⟨c,cp,p₀,B₁,box⟩ := primeBox
  obtain ⟨D,certificate⟩ := cert
  let H := max 1 (A*D)
  obtain ⟨_,B₂,choose⟩ := good.2 K 0 H (4/5) (le_max_left ..) (by norm_num)
  obtain ⟨B₃,size⟩ := eventually_atTop.mp <|
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).eventually_gt_atTop (2:ℝ)).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5)).eventually_gt_atTop ((p₀:ℝ)^finrank ℚ K))
  refine ⟨c,cp,max (max 2 B₁) (max B₂ B₃),?_⟩
  intro B high F hom width G geo model
  obtain ⟨early,late⟩ := max_le_iff.mp high
  obtain ⟨two,time₁⟩ := max_le_iff.mp early
  obtain ⟨time₂,time₃⟩ := max_le_iff.mp late
  obtain ⟨sep,large⟩ := size B time₃
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have hT : 2≤B^A := two.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one hA)
  obtain ⟨z,nz,sz,keep⟩ := certificate F (B^A) hT hom width geo model
  let S : Finset (𝓞 K) := {z}
  have card : (S.card:ℝ)≤H := by simpa only [S,Finset.card_singleton,Nat.cast_one] using le_max_left 1 (A*D)
  have norm (v) (mem : v∈S) : v≠0 ∧ |(Algebra.norm ℚ (v:K):ℚ)|≤B^H := by
    obtain rfl : v=z := Finset.mem_singleton.mp mem
    refine ⟨nz,?_⟩
    rw [absNorm_span_eq_abs_fieldNorm,←Real.rpow_mul_natCast bp.le] at sz
    exact sz.trans (Real.rpow_le_rpow_of_exponent_le one (le_max_right ..))
  obtain ⟨P,small,_,avoidP⟩ := (choose B time₂).2 S (B^(4/5:ℝ)) card le_rfl norm
  obtain ⟨Q,big,_,avoidQ⟩ := (choose B time₂).2 S (B^(6/5:ℝ)) card (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) norm
  have apart : Q≠P := by
    rintro rfl
    apply (not_lt_of_ge (big.2.2.1.trans small.2.2.2))
    calc
      2*B^(4/5:ℝ) < B^(2/5:ℝ)*B^(4/5:ℝ) := mul_lt_mul_of_pos_right sep (Real.rpow_pos_of_pos bp _)
      _ = B^(6/5:ℝ) := by rw [←Real.rpow_add bp];norm_num
  let : P.IsMaximal := small.2.1.isMaximal small.1
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field P
  let _ := Ideal.Quotient.field Q
  have kp := keep (𝓞 K ⧸ P) (Ideal.Quotient.mk P)
    (fun hit ↦ avoidP z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp hit))
  have kq := keep (𝓞 K ⧸ Q) (Ideal.Quotient.mk Q)
    (fun hit ↦ avoidQ z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp hit))
  exact box B time₁ P Q small big apart.symm F hom (finiteBaseSixResidueFrame_ne_zero kp)
    (shiftPrime_largeCharacteristic K large big (Ideal.Quotient.mk Q) Ideal.mk_ker) kq

/-- The exact predicate in `Claim.finiteBaseSixOutputs`, with an arbitrary rational presentation
and only its output conditions imposed over the algebraic closure. -/
theorem finiteBaseSix_sharpOfCertificate (good : Claim.goodReduction)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (cert : finiteBaseSixReductionCertificate K n)
    (box : finiteBaseSixPrimeBox K n) :
    sharp K n (fun F _ ↦ ∃ H : NormalForms K 4 6, H.hasModel F ∧
      ∃ M : NormalForms (Alg K) 4 6, (∀ i,M.outputs i=geometric (H.outputs i)) ∧ M.base.Finite ∧ M.genericallyFinite) := by
  obtain ⟨c,positive,count⟩ := sharp_of_scaledIntegralBoxes K n finiteBaseSixResidueFrame
    (fun _ na frame ↦ finiteBaseSixResidueFrame_scale na frame) (finiteBaseSix_integralBox good K n cert box)
  exact ⟨c,positive,fun F geo B two model ↦ count F geo B two (finiteBaseSixResidueFrame_iff.mpr model)⟩

end DimensionGrowth
