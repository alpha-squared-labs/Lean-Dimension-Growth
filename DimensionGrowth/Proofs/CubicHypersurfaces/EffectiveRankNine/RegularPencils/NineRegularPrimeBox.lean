/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularOriginalRows
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalPrimeBox

/-! The original number-field box at the two good primes in the nine-variable fourth-moment argument. -/
public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.NineRegular

/-- Before selecting the primes, the fifth-scale estimate on every original
low-coefficient, short-free box with at least ten coordinates. -/
theorem primeBox_of_inputs (moment : Claim.twoOutputMoment) (gauss : Claim.quadraticAndScalarSums)
    (projection : Claim.projectScalarStrata) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (ten : 10≤n) (D : ℝ) (oneD : 1≤D) :
    ∃ (p₀ : ℕ) (c : ℝ), 0<c ∧ ∃ B₀ : ℝ, ∀ B≥B₀, ∀ I J : Ideal (𝓞 K),
      I∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n),F.IsHomogeneous 3 → map (Ideal.Quotient.mk I) F≠0 → p₀<ringChar (𝓞 K ⧸ J) →
        let G := map (Ideal.Quotient.mk J) F
        geoForm 3 G → effective G=9 → ternaryBlock G 6 true →
        let g := map (algebraMap (𝓞 K) K) F
        largeCoefficients g (D*B^(19/25:ℝ)) → shortFree g (D*B) →
        CardBound (zeroBox g B) (c*B^((n:ℝ)-2)) := by
  obtain ⟨p,b,C,rows⟩ := originalRows n moment gauss projection
  -- At effective dimension nine these parameters give the single-transform
  -- exponent six and invoke the short-free vertex-shift estimate.
  obtain ⟨c,pos,T,box⟩ := MovingRadical.primeBox_of_budget budget K n 7 4 1 b C ten
    (by decide) (by decide) (by decide) (by decide) (by omega) D oneD
  refine ⟨p,c,pos,T,?_⟩
  intro B high I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  intro F cubic nz char G geo eff shape g coeff short
  apply box B high I J small big apart F cubic nz geo eff _ (fun _ ↦ ⟨coeff,short⟩)
  obtain ⟨H,O,adm,low,localRows⟩ := rows (𝓞 K ⧸ J) char G geo eff shape
  refine ⟨H,O,adm,low,?_⟩
  intro ψ nt
  obtain ⟨single,ordinary,opposite⟩ := localRows ψ nt
  refine ⟨fun l ↦ ?_,ordinary,opposite⟩
  simpa only [Nat.reduceAdd,show 0<1 by decide,ite_true,Nat.cast_ofNat,
    show (7:ℝ)+1-4/2=6 by norm_num] using single l

/-- The prescribed-prime bound using the proved `Claim.twoOutputMoment`, GAUSS and SCALAR inputs. -/
theorem primeBox (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (ten : 10≤n) (D : ℝ) (oneD : 1≤D) :
    ∃ (p₀ : ℕ) (c : ℝ), 0<c ∧ ∃ B₀ : ℝ, ∀ B≥B₀, ∀ I J : Ideal (𝓞 K),
      I∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n),F.IsHomogeneous 3 → map (Ideal.Quotient.mk I) F≠0 → p₀<ringChar (𝓞 K ⧸ J) →
        let G := map (Ideal.Quotient.mk J) F
        geoForm 3 G → effective G=9 → ternaryBlock G 6 true →
        let g := map (algebraMap (𝓞 K) K) F
        largeCoefficients g (D*B^(19/25:ℝ)) → shortFree g (D*B) →
        CardBound (zeroBox g B) (c*B^((n:ℝ)-2)) :=
  primeBox_of_inputs twoOutputMoment quadraticAndScalarSums_proved projectScalarStrata budget K n ten D oneD

end DimensionGrowth.NineRegular
