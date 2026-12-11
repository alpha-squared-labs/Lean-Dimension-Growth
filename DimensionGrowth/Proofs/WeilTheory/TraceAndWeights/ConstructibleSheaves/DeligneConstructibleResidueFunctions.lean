/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleGraphStrata
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleGraphStrata
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePolynomialGaloisDescent

/-! The reduced closure and the polynomial phase classes used by a shared
rank model descend to the parameter field even if its domain is nonclosed. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne
open FourierConstructibleCurve
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {m n : ℕ} (A : Phase k m n) (t : Vec (Alg k) m)
local notation "Ω" => Alg k
local notation "F" => parameterResidueField t
local notation "S" => A.domain t
local notation "V" => vanishingIdeal Ω (S)
local notation "φ" => MvPolynomial.map (σ := Fin n) (algebraMap F Ω)
local notation "R" => fourierComponentRing (S)

def residueClosureIdeal : Ideal (Poly F n) := (V).comap (φ)

/-- Scalar extension gives the actual defining ideal of the reduced closure,
without a further reduction after extension. -/
theorem residueClosureIdeal_map (desc : A.definedOver) : (residueClosureIdeal A t).map (φ) = (V) := by
  let : IsAlgClosure F Ω := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := k) (A := Ω) F⟩
  apply galoisStableIdeal_descends
  intro σ
  have stable (τ : Ω ≃ₐ[F] Ω) x := (residueFibre_stable A desc t τ x).1.mpr
  have conj (τ : Ω ≃ₐ[F] Ω) (p : Poly Ω n) (hp : p ∈ V) : MvPolynomial.map τ.toRingHom p ∈ V :=
    conjugate_represents (S) (fun _ ↦ 0) stable (by simp) hp τ
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr (fun _ ↦ conj σ _))
  intro p hp
  let e := MvPolynomial.mapEquiv (Fin n) σ.toRingEquiv
  have h := Ideal.mem_map_of_mem e.toRingHom (conj σ.symm p hp)
  exact e.apply_symm_apply p ▸ h

/-- Any model with the given phase functions yields arithmetic polynomials
representing its two intrinsic classes. The locus may be any constructible
fibre, provided these original-coordinate models exist. -/
theorem residueModel_parameters (desc : A.definedOver)
    (M : ConstructiblePhaseModel (k := k) (S) (A.value t)) (U : ConstructiblePhaseModel (k := k) (S) (A.unit t)) :
    ∃ P Q : Poly F n, Ideal.Quotient.mk (V) ((φ) P) = M.phase ∧ Ideal.Quotient.mk (V) ((φ) Q) = U.phase := by
  let : IsAlgClosure F Ω := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := k) (A := Ω) F⟩
  have lift {v : Vec Ω n → Ω} (N : ConstructiblePhaseModel (k := k) (S) v)
      (equivariant : ∀ (σ : Ω ≃ₐ[F] Ω) x, x ∈ S → v (extendVec σ.toRingHom x) = σ (v x)) :
      ∃ P : Poly F n, Ideal.Quotient.mk (V) ((φ) P) = N.phase := by
    obtain ⟨q,hq⟩ := Ideal.Quotient.mk_surjective N.phase
    have rep (x) (hx : x ∈ S) : eval x q = v x := by
      have e := N.evaluation_eq ⟨x,zeroLocus_vanishingIdeal_le (S) hx⟩ hx
      rw [← hq] at e
      exact e
    obtain ⟨P,hP⟩ := equivariant_polynomial_descends (E := F) (S) v
      (fun σ x ↦ (residueFibre_stable A desc t σ x).1.mpr) equivariant ⟨q,rep⟩
    refine ⟨P,geometricPhase_class_unique _ _ (fun x hx ↦ ?_) N.evaluation_eq⟩
    exact (eval₂_eq_eval_map (algebraMap F Ω) x.val P).symm.trans (hP x.val hx)
  obtain ⟨P,hP⟩ := lift M (fun σ x hx ↦ ((residueFibre_stable A desc t σ x).2 hx).1)
  obtain ⟨Q,hQ⟩ := lift U (fun σ x hx ↦ ((residueFibre_stable A desc t σ x).2 hx).2)
  exact ⟨P,Q,hP,hQ⟩

end DimensionGrowth.Deligne
