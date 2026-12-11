/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOriginalBoxRows
public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.FixedTableKernelAverage
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSixPrimeBox
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! Completion of the full six-polar correlation on its original
ground-field mask at the fifth scale, including all vertex shifts. -/
public noncomputable section
open Module NumberField
open scoped Classical SchwartzMap
namespace DimensionGrowth.SixPolarBinaryModel

theorem maskedAverage_of_rows (estimate : BinaryCorrelationEstimate) (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n)
    (basis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ,ℂ)) :
    ∃ (C B₀ : ℝ) (p : ℕ),0≤C ∧ ∀ B ≥ B₀, ∀ (t : ℝ) (ht : 0<t), t^(finrank ℚ K)=B →
      ∀ (I J : Ideal (𝓞 K)), I∈primeDyad K (B^(4/5:ℝ)) →
        ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        let k := 𝓞 K ⧸ J
        ∀ [Fintype k] (F : Poly k n),p<ringChar k → residuePlanePair F →
          ∃ W : Submodule k (Vec k n),finrank k W+2≤n ∧
            let S := (W : Set (Vec k n))ᶜ
            let red := fun x : Vec (𝓞 K) n ↦ Ideal.Quotient.mk J ∘ x
            ∀ (D : Finset (Vec (𝓞 K) n)), (D : Set _)⊆shiftPool (K:=K) n I B →
              (∑ h∈D, ‖∑' x : Vec (𝓞 K) n, shiftProduct basis w t ht h x*
                (centered F S (red x+red h)*centered F S (red x))‖)/(B^(1/5:ℝ))^n ≤ C*B^((n:ℝ)-16/5) := by
  obtain ⟨baseTable,exponents,localTable⟩ := estimate
  obtain ⟨a,b,p,ap,localRows⟩ := originalBoxRows_of_rows localTable n
  let M := max 1 a
  have mo : 1≤M := le_max_left ..
  let table := quotientFrequencyTable (n-10) baseTable
  have exps := quotientFrequency_fifthExponent hn baseTable (by
    intro e mem;exact (exponents e mem).trans_eq (by norm_num))
  obtain ⟨C,cp,estimate⟩ := fixedTable_kernelAverage (arithmeticDisplacementBudget_of_boxes boxesAndGrid_proved)
    K n b table basis w M mo
  refine ⟨C,max 2 ((2:ℝ)^finrank ℚ K*M+1),p,cp,?_⟩
  intro B high t ht vol I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ F char model
  obtain ⟨W,rank,_,allChars⟩ := localRows k char F model
  refine ⟨W,rank,?_⟩
  intro S red D pool
  have two : 2≤B := (le_max_left ..).trans high
  have bp : 0<B := by linarith
  have room : (2:ℝ)^finrank ℚ K*M<B := by linarith [(le_max_right (2:ℝ) ((2:ℝ)^finrank ℚ K*M+1)).trans high]
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nt : ψ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  let g (h x : Vec k n) := centered F S (x+h)*centered F S x
  let V (z : Vec k (n+n)) := correlationFT ψ (centered F S) (front z) (back z)
  have tab : rows V table b M := by
    obtain ⟨Z,sets,points⟩ := allChars ψ nt
    refine ⟨Z,sets,?_⟩
    intro z
    obtain ⟨a,mem,inside,bound⟩ := points z
    exact ⟨a,mem,inside,bound.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  have ft (h l : Vec k n) : singleFT ψ (g h) l=V (Fin.append h l) := by
    simp only [V,show front (Fin.append h l)=h from funext (Fin.append_left h l),
      show back (Fin.append h l)=l from funext (Fin.append_right h l)]
    rfl
  have bound := estimate (1/5) (by norm_num) (by norm_num) exps B t ht two room vol I J
    (by norm_num;exact small) (by norm_num;exact big) apart ψ nt g D
    (fun h hit i ↦ ⟨(pool hit).1 i,(pool hit).2.1 i,fun v ↦ ((pool hit).2.2 i v).trans (le_mul_of_one_le_left bp.le mo)⟩)
    V tab (fun h _ l ↦ (congrArg norm (ft (red h) l)).le)
  simpa only [show ∀ x : ℝ,x-3-1/5=x-16/5 from fun _ ↦ by ring] using bound

theorem maskedAverage (top : Claim.topDegreeTwists) (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n)
    (basis : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ,ℂ)) :
    ∃ (C B₀ : ℝ) (p : ℕ),0≤C ∧ ∀ B ≥ B₀, ∀ (t : ℝ) (ht : 0<t), t^(finrank ℚ K)=B →
      ∀ (I J : Ideal (𝓞 K)), I∈primeDyad K (B^(4/5:ℝ)) →
        ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        let k := 𝓞 K ⧸ J
        ∀ [Fintype k] (F : Poly k n),p<ringChar k → residuePlanePair F →
          ∃ W : Submodule k (Vec k n),finrank k W+2≤n ∧
            let S := (W : Set (Vec k n))ᶜ
            let red := fun x : Vec (𝓞 K) n ↦ Ideal.Quotient.mk J ∘ x
            ∀ (D : Finset (Vec (𝓞 K) n)), (D : Set _)⊆shiftPool (K:=K) n I B →
              (∑ h∈D, ‖∑' x : Vec (𝓞 K) n, shiftProduct basis w t ht h x*
                (centered F S (red x+red h)*centered F S (red x))‖)/(B^(1/5:ℝ))^n ≤ C*B^((n:ℝ)-16/5) :=
  maskedAverage_of_rows (binaryCorrelationEstimate_of_topDegreeTwists top) K n hn basis w

end DimensionGrowth.SixPolarBinaryModel
