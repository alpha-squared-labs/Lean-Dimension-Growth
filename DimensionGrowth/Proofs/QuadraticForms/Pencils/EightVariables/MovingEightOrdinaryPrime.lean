/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOrdinaryBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftPrime
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarBoxWeight
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.VariableDegreeSurfaceCut

/-! Select a single large prime ideal carrying both the congruence count
for the original enlarged box and the exclusion for a prescribed subspace
of displacements. The original small dyadic prime may be prescribed. -/

public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.MovingEightPair

/-- For any fixed number field and chosen small ideal the actual large ideal
avoids the prescribed certificate, retains a geometric cubic and controls
false displacements into D. On that very ideal every admissible ordinary
estimate gives the uniform ten-coordinate integral zero count. -/
theorem ten_zeroBox_at_selectedPrime (K : Type) [Field K] [NumberField K] (b : ℕ)
    (A M U T ε : ℝ) (ao : 1≤A) (mo : 1≤M) (up : 0≤U) (ep : 0<ε) :
    ∃ R > (0:ℝ), ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀,
      ∀ (D : Submodule K (Vec K 10)) (F : Poly (𝓞 K) 10),
      let G := map (algebraMap (𝓞 K) K) F
      planeHeight D≤M*B^M → geoForm 3 G → largeCoefficients G (M*B^(19/25:ℝ)) →
      shortFree G (M*B) → ∀ I∈primeDyad K (B^(4/5:ℝ)), ∀ t : 𝓞 K,
      t≠0 → ((Ideal.span {t}).absNorm:ℝ)≤B^T →
      ∃ J, ∃ big : J∈primeDyad K (B^(6/5:ℝ)),
        J≠I ∧ t∉J ∧
        (∀ (k : Type) [Field k] (φ : 𝓞 K →+* k), RingHom.ker φ=J → geoForm 3 (map φ F)) ∧
        CardBound {h∈shiftPool (K:=K) 10 I B | (fun i ↦ (h i:K))∉D ∧ inReduction D J h}
          (R*(B^(1/5:ℝ))^10*Real.log (B^(6/5:ℝ))/(B^(6/5:ℝ))) ∧
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        ∀ [Fintype (𝓞 K ⧸ J)] (H : Submodule (Alg (𝓞 K ⧸ J)) (Vec (Alg (𝓞 K ⧸ J)) 10))
          (O : Set (Vec (Alg (𝓞 K ⧸ J)) 10)), admissibleOpen H O b → ordinaryAverage F I J B A U O →
            CardBound (zeroBox G B) (C*B^(8+ε)) := by
  obtain ⟨R,B₁,rp,primes⟩ := shiftPrime_rawCounts_avoiding publishedCounting_proved K 10
    (by decide) M A mo ao T
  obtain ⟨C,cp,B₂,count⟩ := ten_zeroBox_of_ordinary K b A M U R ε ao mo up rp.le ep
  obtain ⟨B₃,smallGood⟩ := fourPolar_smallPrime (K:=K) M (zero_le_one.trans mo)
  refine ⟨R,rp,C,cp,max (max B₁ B₂) B₃,?_⟩
  intro B hi D F G height geo coeff free I small t nt budget
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (max_le_iff.trans (and_congr_left fun _ ↦ max_le_iff)).mp hi
  obtain ⟨J,big,apart,avoids,good,shifts,raw⟩ := primes B h₁ D F height geo coeff I small t nt budget
  refine ⟨J,big,apart,avoids,good,shifts,?_⟩
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ H O adm mean
  have nz : F≠0 := by
    rintro rfl
    exact geo.2.ne_zero (by simp [G,geometric])
  have hom := IsHomogeneous.of_map (RingOfIntegers.coe_injective (K:=K)) geo.1
  exact count B h₂ I J small big apart F hom coeff free (smallGood B h₃ F nz coeff I small)
    (good _ (Ideal.Quotient.mk J) Ideal.mk_ker) H O adm mean raw

end DimensionGrowth.MovingEightPair
