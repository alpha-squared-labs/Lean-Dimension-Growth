/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightResidueFrame
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOrdinaryAverage
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOrdinaryPrime
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagPrimeBoxes
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! An adapted residue presentation at a prime avoiding one controlled
integer suffices for the uniform ten-coordinate number-field box. -/
public noncomputable section
open MvPolynomial NumberField Module
open scoped Classical
namespace DimensionGrowth.MovingEightPair

set_option maxHeartbeats 700000 in
/-- The constants precede the integral equation and its certificate.
At the selected prime the endpoint and the entire local table are constructed
from the moving presentation over the residue field. -/
theorem ten_zeroBox_of_residueModels (K : Type) [Field K] [NumberField K] (M T ε : ℝ)
    (mo : 1≤M) (ep : 0<ε) :
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ F : Poly (𝓞 K) 10,
      let G := map (algebraMap (𝓞 K) K) F
      geoForm 3 G → largeCoefficients G (M*B^(19/25:ℝ)) → shortFree G (M*B) →
      ∀ t : 𝓞 K, t≠0 → ((Ideal.span {t}).absNorm:ℝ)≤B^T →
        (∀ J ∈ primeDyad K (B^(6/5:ℝ)), t∉J →
          let G₀ := map (Ideal.Quotient.mk J) F
          ∀ [J.IsMaximal], letI := Ideal.Quotient.field J
          effective G₀=8 ∧ movingEight (geometric G₀) ∧ movingEight G₀) →
        CardBound (zeroBox G B) (C*B^(8+ε)) := by
  obtain ⟨d,table⟩ := original_nonopposite_fitsFifth 10
  obtain ⟨A,ao,U,B₁,up,ordinary⟩ := tenCoordinate_ordinary_of_nonopposite K d 88
  obtain ⟨_,_,C,cp,B₂,select⟩ := ten_zeroBox_at_selectedPrime K 23 A M U T ε ao mo up ep
  obtain ⟨B₃,smallPrime⟩ := positiveFlag_smallPrime K 10 M
  let D := (⊥ : Submodule K (Vec K 10))
  let limit := max (planeHeight D) ((3:ℝ)^(finrank ℚ K)+1)
  refine ⟨C,cp,max (max B₁ B₂) (max B₃ (max 2 limit)),?_⟩
  intro B high F G geo coefficients free t nt normT certificate
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := (max_le_iff.trans (and_congr max_le_iff max_le_iff)).mp high
  obtain ⟨two,lim⟩ := max_le_iff.mp h₄
  have bo : 1≤B := by linarith
  have wide (a : ℝ) (ha : 1≤a) : B≤B^a := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le bo ha
  have plane : planeHeight D≤M*B^M := ((le_max_left ..).trans lim).trans
    ((wide M mo).trans (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans bo) _) mo))
  obtain ⟨I,small,_,_⟩ := smallPrime B h₃ F geo coefficients
  obtain ⟨J,big,apart,avoids,good,_,finish⟩ := select B h₂ D F plane geo coefficients free I small t nt normT
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  let k := 𝓞 K ⧸ J
  let φ := Ideal.Quotient.mk J
  let G₀ := map φ F
  have char : 3<ringChar k := shiftPrime_largeCharacteristic K
    ((lt_of_lt_of_le (by linarith : (3:ℝ)^(finrank ℚ K)<3^(finrank ℚ K)+1)
      ((le_max_right ..).trans lim)).trans_le (wide _ (by norm_num))) big φ Ideal.mk_ker
  have nonzero (i : ℕ) (lo : 0 < i) (hi : i ≤ 3) : (i:k)≠0 := fun z ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k i).mp z))
  let : NeZero (2:k) := ⟨by simpa using nonzero 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nonzero 3 (by decide) (by decide)⟩
  have geometricGood : geoForm 3 G₀ := good k φ Ideal.mk_ker
  obtain ⟨eff,moving,ground⟩ := certificate J big avoids
  obtain ⟨L,G',P,b,H,onto,eq,hom,reg,rank,hb,hH,nz,form,frame⟩ :=
    normalized_residue_quotient char geometricGood.1 ground
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nontriv : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  have localTable := table k G' P b H hom reg rank hb hH nz form frame ψ nontriv (by omega) L onto
  have openSet := endpointOpen_original L onto P reg H hH nz
  apply finish _ _ openSet.1
  apply ordinary B h₁ I J small big apart F ψ nontriv char geometricGood eff moving L onto P reg H hH nz
  rw [show map (Ideal.Quotient.mk J) F=linearPullback L G' from eq]
  exact localTable

end DimensionGrowth.MovingEightPair
