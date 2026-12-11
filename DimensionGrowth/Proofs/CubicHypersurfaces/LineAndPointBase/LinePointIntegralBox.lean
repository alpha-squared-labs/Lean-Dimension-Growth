/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointGoodPrimeBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointReductionCertificate
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftVertexReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagShiftPrime
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.IdealShifts

/-! Uniform integral boxes after choosing both primes on the same
bounded-norm specialization certificate of the count with a base line and isolated points. -/
public noncomputable section
open Module MvPolynomial NumberField Filter
open scoped Classical Topology
namespace DimensionGrowth.LinePoint
open EllipticArtinSchreier

theorem integralBox_of_small (good : Claim.goodReduction) (budgetArith : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (gauss : Claim.quadraticAndScalarSums) (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (support : Claim.fourNormalRows)
    (diagonal : Claim.fourNormalSingle)
    (f : ℕ) (four : 4≤f) (six : f≤6) (K : Type) [Field K] [NumberField K] (n : ℕ) (fit : f+4≤n)
    (A D : ℝ) (oneA : 1≤A) (oneD : 1≤D) :
    ∃ c > (0:ℝ), ∃ R ≥ (1:ℝ), ∃ B₀,∀ B≥B₀,∀ F : Poly (𝓞 K) n,F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) (B^A)) → let G := map (algebraMap (𝓞 K) K) F
      geoForm 3 G → singularCodim G 3 → geomNormal G 4 f (fun M ↦ lineAndPoints M.base ∧ ∀ y≠0,affineDim (M.fiber y)≤1) →
      (6≤f ∨ (10≤n ∧ largeCoefficients G (D*B^(19/25:ℝ)) ∧ shortFree G (R*B))) →
      CardBound (zeroBox G B) (c*B^((n:ℝ)-2)) := by
  obtain ⟨c,cp,R,ro,p,B₁,box⟩ := goodPrimeBox_of_small budgetArith difference gauss base ι orth fourier support diagonal f four six K n fit
  obtain ⟨B₂,nonvertex⟩ := scaledShiftPool_nonvertex K n D R oneD ro
  obtain ⟨d,cert⟩ := reductionCertificate_of_small K n f (by omega)
  let H := max 1 (A*d)
  obtain ⟨_,B₃,choose⟩ := good.2 K 0 H (4/5) (le_max_left ..) (by norm_num)
  obtain ⟨B₄,threshold⟩ := eventually_atTop.mp <|
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).eventually_gt_atTop (2:ℝ)).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5)).eventually_gt_atTop ((p:ℝ)^finrank ℚ K))
  refine ⟨c,cp,R,ro,max (max 2 B₁) (max B₂ (max B₃ B₄)),?_⟩
  rintro B high F hom width G geo cod model vertices
  obtain ⟨early,late⟩ := max_le_iff.mp high
  obtain ⟨two,t₁⟩ := max_le_iff.mp early
  obtain ⟨t₂,later⟩ := max_le_iff.mp late
  obtain ⟨t₃,t₄⟩ := max_le_iff.mp later
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  obtain ⟨sep,large⟩ := threshold B t₄
  have wide : 2≤B^A := two.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one oneA)
  obtain ⟨z,nz,sz,keep⟩ := cert F (B^A) wide hom width geo ⟨cod,model⟩
  let S : Finset (𝓞 K) := {z}
  have card : (S.card:ℝ)≤H := by simpa only [S,Finset.card_singleton,Nat.cast_one] using le_max_left 1 (A*d)
  have size (u) (h : u∈S) : u≠0 ∧ |(Algebra.norm ℚ (u:K):ℚ)|≤B^H := by
    obtain rfl : u=z := Finset.mem_singleton.mp h
    rw [absNorm_span_eq_abs_fieldNorm,←Real.rpow_mul_natCast bp.le] at sz
    exact ⟨nz,sz.trans (Real.rpow_le_rpow_of_exponent_le one (le_max_right ..))⟩
  obtain ⟨P,small,_,avoidP⟩ := (choose B t₃).2 S (B^(4/5:ℝ)) card le_rfl size
  obtain ⟨J,big,_,avoidJ⟩ := (choose B t₃).2 S (B^(6/5:ℝ)) card (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) size
  have apart : P≠J := by
    rintro rfl
    apply (not_lt_of_ge (big.2.2.1.trans small.2.2.2))
    calc 2*B^(4/5:ℝ)<B^(2/5:ℝ)*B^(4/5:ℝ) := mul_lt_mul_of_pos_right sep (Real.rpow_pos_of_pos bp _)
         _=B^(6/5:ℝ) := by rw [←Real.rpow_add bp];norm_num
  let : P.IsMaximal := small.2.1.isMaximal small.1
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field P
  let _ := Ideal.Quotient.field J
  have kp := keep (𝓞 K ⧸ P) (Ideal.Quotient.mk P)
    (fun h ↦ avoidP z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨geoj,_,codj,shape⟩ := keep (𝓞 K ⧸ J) (Ideal.Quotient.mk J)
    (fun h ↦ avoidJ z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp h))
  apply box B t₁ P J small big apart F hom kp.1.irreducible.ne_zero
    (shiftPrime_largeCharacteristic K large big (Ideal.Quotient.mk J) Ideal.mk_ker) geoj codj shape
  rcases vertices with six|⟨ten,coeff,free⟩
  · exact Or.inl six
  refine Or.inr ⟨ten,?_⟩
  intro h shift closed
  by_contra nonzero
  have survives := nonvertex B t₂ F (hom.map _) coeff free P small J big apart.symm h shift nonzero
  rw [shiftIntegralPolar_map] at survives
  exact survives (by simpa only [vertex,Set.mem_ofPred_eq,polar,shiftIntegralPolar,smul_eq_C_mul] using closed)


theorem integralBox (good : Claim.goodReduction) (budgetArith : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (gauss : Claim.quadraticAndScalarSums) (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (support : Claim.fourNormalRows)
    (diagonal : Claim.fourNormalSingle)
    (f : ℕ) (five : 5≤f) (six : f≤6) (K : Type) [Field K] [NumberField K] (n : ℕ) (fit : f+4≤n)
    (A D : ℝ) (oneA : 1≤A) (oneD : 1≤D) :
    ∃ c > (0:ℝ), ∃ R ≥ (1:ℝ), ∃ B₀,∀ B≥B₀,∀ F : Poly (𝓞 K) n,F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) (B^A)) → let G := map (algebraMap (𝓞 K) K) F
      geoForm 3 G → singularCodim G 3 → geomNormal G 4 f (fun M ↦ lineAndPoints M.base) →
      (6≤f ∨ (10≤n ∧ largeCoefficients G (D*B^(19/25:ℝ)) ∧ shortFree G (R*B))) →
      CardBound (zeroBox G B) (c*B^((n:ℝ)-2)) := by
  obtain ⟨c,cp,R,ro,B₀,est⟩ := integralBox_of_small good budgetArith difference gauss base ι orth fourier support diagonal
    f (by omega) six K n fit A D oneA oneD
  refine ⟨c,cp,R,ro,B₀,?_⟩
  rintro B large F hom width G geo cod ⟨M,pres,shape⟩
  exact est B large F hom width geo cod ⟨M,pres,shape,smallFibres M five shape⟩

end DimensionGrowth.LinePoint
