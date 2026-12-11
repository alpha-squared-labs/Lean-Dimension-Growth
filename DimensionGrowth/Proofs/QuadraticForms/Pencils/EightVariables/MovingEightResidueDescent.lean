/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightPrimeBox
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightProjectiveBox
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightReductionCertificate
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.ResidueCubicQuotient
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool

/-! One finite-field descent statement, on eight vertex-free variables,
suffices for the remaining moving-pencil count at every original height. -/
@[expose] public noncomputable section
open MvPolynomial Module NumberField
namespace DimensionGrowth.MovingEightPair

def residueFrameDescent : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (G : Poly k 8), 3<ringChar k →
    geoForm 3 G → effective G=8 → movingEight (geometric G) → movingEight G

private theorem descend_original (descent : residueFrameDescent) {k : Type} [Field k] [Fintype k]
    {n : ℕ} {F : Poly k n} (char : 3<ringChar k) (geo : geoForm 3 F) (eff : effective F=8)
    (moving : movingEight (geometric F)) : movingEight F := by
  obtain ⟨G,L,J,split,eq,full,geoG⟩ := residueCubic_effectiveQuotient char geo eff
  have onto : Function.Surjective L := fun v ↦ ⟨J v,split v⟩
  have model := (movingEight_geometric_quotient_iff L onto eq full).mp moving
  obtain ⟨P,b,H,hb,hH,nz,reg,members,R,sur,values⟩ := descent k G char geoG full model
  exact ⟨P,b,H,hb,hH,nz,reg,members,R.comp L,sur.comp onto,fun x ↦
    (eq ▸ eval_linearPullback L x G).trans (values (L x))⟩

set_option maxHeartbeats 700000 in
/-- The good-prime certificate is constructed from the original integral
coefficients. Only descent of the geometric presentation on the eight
effective coordinates is required at the remaining finite-field step. -/
theorem tenIntegral_of_residueDescent (descent : residueFrameDescent) (K : Type)
    [Field K] [NumberField K] : tenIntegralBound K := by
  obtain ⟨D,certificate⟩ := MovingEightSpecialization.reductionCertificate K 10
  intro A ao
  refine ⟨A,ao,?_⟩
  intro ε ep
  obtain ⟨C,cp,T,box⟩ := ten_zeroBox_of_residueModels K A (2*(D:ℝ)) ε ao ep
  let largeChar := (3:ℝ)^(finrank ℚ K)+1
  refine ⟨C,cp,max T (max A largeChar),?_⟩
  intro B high two F G geo eff model coeff free
  obtain ⟨enough,hA,room⟩ := (max_le_iff.trans (and_congr_right fun _ ↦ max_le_iff)).mp high
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have square : 2≤B^2 := by nlinarith
  have width : A*B^(19/25:ℝ)≤B^2 := by
    rw [pow_two]
    have power := Real.rpow_le_rpow_of_exponent_le one (by norm_num : (19/25:ℝ)≤1)
    rw [Real.rpow_one] at power
    exact mul_le_mul hA power (Real.rpow_nonneg bp.le _) bp.le
  have original (d) : integralWidth (F.coeff d:K) (B^2) := by
    by_cases mem : d∈G.support
    · have hw := coeff d mem
      change integralWidth ((map (algebraMap (𝓞 K) K) F).coeff d) _ at hw
      rw [coeff_map] at hw
      exact ⟨hw.1,fun v ↦ (hw.2 v).trans width⟩
    · have zero := MvPolynomial.notMem_support_iff.mp mem
      change (map (algebraMap (𝓞 K) K) F).coeff d=0 at zero
      rw [coeff_map] at zero
      change integralWidth (algebraMap (𝓞 K) K (F.coeff d)) _
      rw [zero]
      exact ⟨isIntegral_zero,fun v ↦ by simp [finrank_pos.ne',sq_nonneg]⟩
  obtain ⟨t,nt,normT,keep⟩ := certificate F (B^2) square (IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1)
    original eff model
  apply box B enough F geo coeff free t nt
  · simpa only [←Real.rpow_natCast B 2,←Real.rpow_mul_natCast bp.le,Nat.cast_ofNat] using normT
  intro J big avoids G₀ _
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  let k := 𝓞 K ⧸ J
  let φ := Ideal.Quotient.mk J
  have threshold : (3:ℝ)^(finrank ℚ K)<largeChar := by dsimp [largeChar]; linarith
  have char : 3<ringChar k := shiftPrime_largeCharacteristic K
    ((threshold.trans_le room).trans_le
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one (by norm_num : (1:ℝ)≤6/5)))
    big φ Ideal.mk_ker
  obtain ⟨prime,rank,moving⟩ := keep k φ (fun eq ↦ avoids (Ideal.Quotient.eq_zero_iff_mem.mp eq))
  exact ⟨rank,moving,descend_original descent char (prime geo) rank moving⟩

end DimensionGrowth.MovingEightPair
