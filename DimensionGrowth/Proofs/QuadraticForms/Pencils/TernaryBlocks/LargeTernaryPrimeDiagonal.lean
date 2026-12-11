/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilDiagonal

/-! The original fifth-scale lattice diagonal of the count for a large ternary quadratic block, including the
vertex annihilator and the three normal variables in the Gauss exponent. -/

public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical SchwartzMap
namespace DimensionGrowth

/-- For the given mask and additive character, the single-transform bound
on the effective quotient and its exact vertex support bound the weighted
second moment on the original number-field lattice at the dyadic prime J. -/
theorem largeTernary_primeDiagonal {K : Type} [Field K] [NumberField K] (n m : ℕ) (wide : 7≤m) (fits : m+3≤n)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (one : 1≤A) :
    ∃ C ≥ (0:ℝ),∃ B₀, ∀ B≥B₀,∀ (t : ℝ), 0<t → t^(finrank ℚ K)=B →
      ∀ (I J : Ideal (𝓞 K)), I∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ [Fintype (𝓞 K ⧸ J)] (G : Poly (𝓞 K ⧸ J) n) (O : Set (Vec (𝓞 K ⧸ J) n)), effective G=m+3 →
      ∀ (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 → (∀ l, let T := singleFT ψ (centered G O) l
        (¬(∀ v∈vertex G,dot l v=0) → T=0) ∧ ‖T‖≤residueSize (𝓞 K ⧸ J)^(((n-(m+3):ℕ):ℝ)+((m:ℝ)/2+3))) →
      let W := cutoffProduct (m:=n) b u t
      ∀ f : Vec (𝓞 K) n →₀ ℝ, (∀ x,f x=W x*(centered G O ((Ideal.Quotient.mk J) ∘ x)).re) →
        ((f.support : Set _)⊆physicalShiftBox K n (A*B)) → ∑ x∈f.support,(f x)^2≤C*B^n/(J.absNorm:ℝ) := by
  apply RegularPencil.primeDiagonal_of_supportedTransform n (m+3) (by omega) fits _ (by positivity) _ b u w hw A one
  push_cast [Nat.cast_sub fits,Nat.cast_sub (show 2≤n by omega)]
  have gap : (m:ℝ)+3≤n := by exact_mod_cast fits
  have width : (7:ℝ) ≤ m := by exact_mod_cast wide
  linarith

end DimensionGrowth
