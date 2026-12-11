/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Arithmetic
public import DimensionGrowth.Statements.Sources
public import DimensionGrowth.Models
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! The two-prime box estimate for six base-free quaternary quadrics, before the choice of
the prime ideals and reconstruction of the original cubic. -/

@[expose] public noncomputable section
open NumberField MvPolynomial
namespace DimensionGrowth

/-- A prescribed pair of primes for a base-point-free normal system in
the original integral coordinates. The large residue field retains both
geometric integrality and the specified normal presentation. -/
def baseFreeNormalPrimeBox (K : Type) [Field K] [NumberField K] (n t f : ℕ) (α β : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B≥B₀, ∀ P Q : Ideal (𝓞 K),
    P∈primeDyad K (B^α) → ∀ (big : Q∈primeDyad K (B^β)), P≠Q →
    letI : Q.IsMaximal := big.2.1.isMaximal big.1
    letI := Ideal.Quotient.field Q
    ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      3<ringChar (𝓞 K ⧸ Q) → let G := map (Ideal.Quotient.mk Q) F
      geoForm 3 G → geomNormal G t f (fun M ↦ M.base=∅) →
      CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (C*B^((n:ℝ)-2))

def baseFreeSixPrimeBox (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B≥B₀, ∀ P Q : Ideal (𝓞 K),
    P∈primeDyad K (B^(4/5:ℝ)) → ∀ (big : Q∈primeDyad K (B^(6/5:ℝ))), Q≠P →
    letI : Q.IsMaximal := big.2.1.isMaximal big.1
    letI := Ideal.Quotient.field Q
    ∀ F : Poly (𝓞 K) 10, F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      3<ringChar (𝓞 K ⧸ Q) → geomNormal (map (Ideal.Quotient.mk Q) F) 4 6 (fun M ↦ M.base=∅) →
      CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (C*B^((10:ℝ)-2))

end DimensionGrowth
