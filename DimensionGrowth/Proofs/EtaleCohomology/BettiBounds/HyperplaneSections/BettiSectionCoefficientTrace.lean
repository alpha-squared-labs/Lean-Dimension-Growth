/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiCharacterCoefficientField
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkTorusDegree
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiPureSectionBounds
public import Mathlib.RingTheory.Trace.Basic

/-! Restriction to dyadic coefficients replaces a character by the sum of
its coefficient-field conjugates. Their affine Euler-degree bounds add,
including after descent of a section and for a quadratic coordinate twist. -/
@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "K" => characterCoefficientField ι ψ

def coefficientCharacter : AddChar k (K) where
  toFun x := ⟨twoAdicLift ι ψ x, characterValue_mem_field ι ψ x⟩
  map_zero_eq_one' := Subtype.ext (AddChar.map_zero_eq_one _)
  map_add_eq_mul' _ _ := Subtype.ext (AddChar.map_add_eq_mul _ _ _)

def conjugateCharacter (σ : (K) →ₐ[ℚ_[2]] Coeff) : AddChar k ℂ :=
  (ι.comp σ.toRingHom).toMonoidHom.compAddChar (coefficientCharacter ι ψ)

theorem conjugateCharacter_nontrivial (nt : ψ ≠ 1) (σ : (K) →ₐ[ℚ_[2]] Coeff) :
    conjugateCharacter ι ψ σ ≠ 1 := by
  obtain ⟨x,hx⟩ := AddChar.ne_one_iff.mp nt
  refine AddChar.ne_one_iff.mpr ⟨x, fun h ↦ hx ?_⟩
  change (ι.comp σ.toRingHom) (coefficientCharacter ι ψ x) = 1 at h
  rw [← map_one (ι.comp σ.toRingHom)] at h
  have eq := (ι.comp σ.toRingHom).injective h
  rw [← twoAdicLift_apply ι ψ x]
  exact (congrArg (fun a : (K) ↦ ι (a : Coeff)) eq).trans (map_one ι)

theorem coefficientTrace_conjugates (v : (K)) :
    ι (algebraMap ℚ_[2] Coeff (Algebra.trace ℚ_[2] (K) v)) =
      ∑ σ : (K) →ₐ[ℚ_[2]] Coeff, ι (σ v) := by
  rw [trace_eq_sum_embeddings Coeff, map_sum]

variable {M : Type} [Field M] [Fintype M] [Algebra k M] {d : ℕ}

def restrictedSectionTrace (f : Poly M d) (u : Option (Fin d)) : ℕ → ℂ :=
  ∑ σ : (K) →ₐ[ℚ_[2]] Coeff, affineExtensionTrace (extendChar (E := M) (conjugateCharacter ι ψ σ)) f u

theorem restrictedSection_degree (nt : ψ ≠ 1) (odd : ringChar M ≠ 2) (hd : 0 < d)
    (f : Poly M d) (u : Option (Fin d)) (D : ℕ) (large : D*2 < ringChar M) (deg : f.totalDegree ≤ D) :
    PhaseEulerDegreeBound (restrictedSectionTrace ι ψ f u)
      (Module.finrank ℚ_[2] (K) * (2*(D*2+1))^d) := by
  have h := PhaseEulerDegreeBound.sum Finset.univ
    (fun σ ↦ affineExtensionTrace (extendChar (E := M) (conjugateCharacter ι ψ σ)) f u)
    (fun _ ↦ (2*(D*2+1))^d) (fun σ _ ↦ affineEulerDegree_of_pureTori dworkNonseparatedPureTorusDegrees _
      (descendedTraceCharacter_nontrivial _ (conjugateCharacter_nontrivial ι ψ nt σ)) odd hd f u D large deg)
  simpa only [restrictedSectionTrace, Finset.sum_const, Finset.card_univ, AlgHom.card, smul_eq_mul] using h

/-- Evaluation of the underlying dyadic trace over one extension. The
quadratic factor has rational integer values, including zero on the divisor. -/
theorem restrictedSection_fieldSum (E : Type) [Field E] [Fintype E] [Algebra M E]
    (f : Poly M d) (u : Option (Fin d)) :
    (∑ σ : (K) →ₐ[ℚ_[2]] Coeff, affineFieldPhaseSum (extendChar (E := M) (conjugateCharacter ι ψ σ)) f u E) =
      ι (algebraMap ℚ_[2] Coeff (∑ x : Fin d → E, Algebra.trace ℚ_[2] (K)
        (coefficientCharacter ι ψ (Algebra.trace k M (Algebra.trace M E (MvPolynomial.eval₂ (algebraMap M E) x f))) *
          ((u.elim 1 (fun j ↦ quadraticChar E (x j)) : ℤ) : (K))))) := by
  unfold affineFieldPhaseSum
  rw [Finset.sum_comm, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [coefficientTrace_conjugates]
  apply Finset.sum_congr rfl
  intro σ _
  cases u <;> simp [extendChar,conjugateCharacter,MonoidHom.coe_compAddChar]

end DimensionGrowth.BettiPhaseGraph
