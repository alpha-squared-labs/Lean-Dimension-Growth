module
/- Copyright (c) 2026 Alpha Squared Labs. All rights reserved. Released under Apache 2.0 license as described in LICENSE. Authors: Alpha Squared Labs, Codex -/
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.TraceFrequencies
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierWeights

/-! The normalized contribution of a displacement and frequency stratum to two-prime differencing. -/

@[expose] public noncomputable section
open NumberField FourierTransform
open scoped SchwartzMap

namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K] {r n : ℕ}

/-- The real Fourier variable dual to the j-th integral basis coordinate. -/
def basisTrace (b : Module.Basis (Fin r) ℤ (𝓞 K)) (y : K) (j : Fin r) : ℝ :=
  (Algebra.trace ℚ K (y*(b j:K)) : ℚ)

/-- The original displacement and the residue character of each actual frequency. -/
def poissonResidue (Q : Ideal (𝓞 K)) (hQ : Q ≠ ⊥) (ψ : AddChar (𝓞 K ⧸ Q) ℂ)
    (hp : ψ.IsPrimitive) (h : Vec (𝓞 K) n) (y : Vec (dualIdeal Q) n) : Vec (𝓞 K ⧸ Q) (n+n) :=
  Fin.append (fun i ↦ Ideal.Quotient.mk Q (h i))
    (fun i ↦ traceFrequency Q hQ ψ hp (y i) (y i).property)

/-- Fourier weight for the actual shift h, including the averaging and Poisson factors. -/
def normalizedPoissonWeight (b : Module.Basis (Fin r) ℤ (𝓞 K)) (w : 𝓢(ℝ, ℂ))
    (Q : Ideal (𝓞 K)) (L t : ℝ) (ht : 0 < t) (h : Vec (𝓞 K) n) (y : Vec (dualIdeal Q) n) : ℂ :=
  (∏ i, ∏ j, 𝓕 (scaledCorrelationWeight w t ht (b.equivFun (h i) j)) (basisTrace b (y i) j)) /
    ((L:ℂ)^n * (Q.absNorm:ℂ)^n)

namespace Claim

/-- Uniform estimate for a Fourier summand on the original two-prime lattices.
H may be any finite set of the permitted displacements, including the difference set.
The dyadic intervals use the actual ideal norms. -/
def arithmeticDisplacementBudget : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n c : ℕ)
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ, ℂ)) (M β : ℝ), 1 ≤ M →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B θ t : ℝ) (ht : 0 < t), 2 ≤ B → 0 < θ → θ < 1 →
      t^(Module.finrank ℚ K) = B → let L := B^θ
      ∀ (P Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)] (hQ : Q ≠ ⊥),
        P ≠ ⊥ → IsCoprime P Q → B ≤ (P.absNorm:ℝ)*L →
        B*L ≤ (Q.absNorm:ℝ) → (Q.absNorm:ℝ) ≤ 2*B*L →
        2^(Module.finrank ℚ K)*(M*B) < (P.absNorm:ℝ)*Q.absNorm →
        letI := Ideal.Quotient.field Q
        ∀ (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (hψ : ψ ≠ 1) (H : Finset (Vec (𝓞 K) n)),
          (∀ h ∈ H, ∀ i, h i ∈ P ∧ integralWidth (h i:K) (M*B)) →
          ∀ (S : Set (Vec (Alg (𝓞 K ⧸ Q)) (n+n))) (j : ℕ) (v : Vec (𝓞 K ⧸ Q) (n+n) → ℂ),
            complexity S c → codimAtLeast S j →
            (∀ x, ¬geomGrid S x → v x = 0) → (∀ x, ‖v x‖ ≤ M*(Q.absNorm:ℝ)^β) →
            let term := fun z : H × Vec (dualIdeal Q) n ↦
              ‖normalizedPoissonWeight b w Q L t ht z.1.val z.2‖ *
              ‖v (poissonResidue Q hQ ψ (AddChar.IsPrimitive.of_ne_one hψ) z.1.val z.2)‖
            Summable term ∧ (∑' z, term z) ≤ C*(Q.absNorm:ℝ)^β*L^(-(j:ℤ)) ∧
              ((1+θ)*β-θ*j ≤ n-3-θ → (∑' z, term z) ≤ C*B^((n:ℝ)-3-θ))

/-- Displacement budget on finite grids and on the full trace-dual
lattice. -/
def displacementBudget : Prop := dyadicDisplacementBudget ∧ arithmeticDisplacementBudget

end Claim
end DimensionGrowth
