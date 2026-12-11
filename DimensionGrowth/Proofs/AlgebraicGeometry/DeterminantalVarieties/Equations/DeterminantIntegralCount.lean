/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantPrimeBox
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantResidueQuotient
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The two primes for a determinant or trace section in its original
number-field coordinates. Both avoid the certificate for the same
integral equation. The matrix frame is allowed to exist only after
geometric base change. -/

public noncomputable section
open Module NumberField MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth

/-- A row estimate uniform in the residue field gives a bound for the
original integral box. Rank zero of the trace normal denotes the full
matrix. The coefficient width may be any fixed power of the box bound. -/
theorem determinantSection_integralBox (good : Claim.goodReduction)
    (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (K : Type) [Field K] [NumberField K] (n r b p₀ : ℕ) (A C : ℝ) (hA : 1 ≤ A)
    (table : List (ℝ × ℕ))
    (exps : ∀ a ∈ table, (1+(1:ℝ)/4)*a.1-(1/4)*a.2 ≤ (n:ℝ)-3-1/4)
    (localRows : ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (G : Poly k n) (ψ : AddChar k ℂ), geoForm 3 G → ψ ≠ 1 →
      determinantSection (geometric G) r →
      ∃ V : Vec k (n+n) → ℂ, rows V table b C ∧
        ∀ h ∉ vertex G, ∀ l, ‖correlationFT ψ (centered G Set.univ) h l‖ ≤ ‖V (Fin.append h l)‖) :
    ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (F : Poly (𝓞 K) n), F.IsHomogeneous 3 →
      (∀ d, integralWidth (F.coeff d : K) (B^A)) →
      let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → determinantSection (geometric f) r →
      CardBound (zeroBox f B) (c*B^((n:ℝ)-2)) := by
  obtain ⟨c,cp,B₁,box⟩ := quarterTable_goodPrimeBox budget difference K n b C table exps
  obtain ⟨D,certificate⟩ := determinantSection_reductionCertificate K n r
  let H := max 1 (A*D)
  obtain ⟨_,B₂,choose⟩ := good.2 K 0 H (3/4) (le_max_left ..) (by norm_num)
  obtain ⟨B₃,size⟩ := eventually_atTop.mp <|
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).eventually_gt_atTop (2:ℝ)).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/4)).eventually_gt_atTop ((p₀:ℝ)^finrank ℚ K))
  refine ⟨c,cp,max (max 2 B₁) (max B₂ B₃),?_⟩
  intro B high F hom width f geo model
  obtain ⟨early,late⟩ := max_le_iff.mp high
  obtain ⟨two,time₁⟩ := max_le_iff.mp early
  obtain ⟨time₂,time₃⟩ := max_le_iff.mp late
  obtain ⟨sep,large⟩ := size B time₃
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  have hT : 2 ≤ B^A := two.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one hA)
  obtain ⟨z,nz,sz,keep⟩ := certificate F (B^A) hT hom width geo model
  let S : Finset (𝓞 K) := {z}
  have card : (S.card:ℝ) ≤ H := by simpa only [S,Finset.card_singleton,Nat.cast_one] using le_max_left 1 (A*D)
  have norm (u) (mem : u ∈ S) : u≠0 ∧ |(Algebra.norm ℚ (u:K):ℚ)| ≤ B^H := by
    obtain rfl : u=z := Finset.mem_singleton.mp mem
    refine ⟨nz,?_⟩
    rw [absNorm_span_eq_abs_fieldNorm,←Real.rpow_mul_natCast bp.le] at sz
    exact sz.trans (Real.rpow_le_rpow_of_exponent_le one (le_max_right ..))
  obtain ⟨P,small,_,avoidP⟩ := (choose B time₂).2 S (B^(3/4:ℝ)) card le_rfl norm
  obtain ⟨Q,big,_,avoidQ⟩ := (choose B time₂).2 S (B^(5/4:ℝ)) card
    (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) norm
  have apart : P ≠ Q := by
    rintro rfl
    apply (not_lt_of_ge (big.2.2.1.trans small.2.2.2))
    calc
      2*B^(3/4:ℝ) < B^(1/2:ℝ)*B^(3/4:ℝ) := mul_lt_mul_of_pos_right sep (Real.rpow_pos_of_pos bp _)
      _ = B^(5/4:ℝ) := by rw [←Real.rpow_add bp]; norm_num
  let : P.IsMaximal := small.2.1.isMaximal small.1
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field P
  let _ := Ideal.Quotient.field Q
  let k := 𝓞 K ⧸ Q
  let red := Ideal.Quotient.mk Q
  have keptP := keep (𝓞 K ⧸ P) (Ideal.Quotient.mk P)
    (fun hit ↦ avoidP z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp hit))
  have keptQ := keep k red (fun hit ↦ avoidQ z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp hit))
  have char : p₀ < ringChar k := shiftPrime_largeCharacteristic K large big red Ideal.mk_ker
  have rank : 8 ≤ effective (map red F) := by
    rw [keptQ.2.1,←effective_baseChange (E:=Alg K) f]
    change 8 ≤ effective (geometric f)
    rw [determinantSection_effectiveRank model]
    split <;> decide
  have pwin : P ∈ primeDyad K (B^(1-1/4:ℝ)) := by norm_num; exact small
  have qwin : Q ∈ primeDyad K (B^(1+1/4:ℝ)) := by norm_num; exact big
  apply box B time₁ P Q pwin qwin apart F hom keptP.1.irreducible.ne_zero rank
  intro _ ψ nt
  exact localRows k char _ ψ keptQ.1 nt keptQ.2.2

end DimensionGrowth
