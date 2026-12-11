/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneFinitePhaseTrace
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphAmplitude

/-! The finite-fibre branch of WEIL2 for the shared compact rank realization.
Only positive-dimensional geometric fibres need the general mixed-weight theorem. -/
@[expose] public noncomputable section
set_option quotPrecheck false
open scoped Classical
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
variable (seed : EtaleData)

/-- Use the spectrum of pullback on the actual character sections on finite
fibres. The dimension of their weight-zero part is geometric and independent
of the field over which the parameter is evaluated. -/
def withFinitePhaseSpectra : EtaleData :=
  {seed with
    eigenvalues := fun A ψ j z i ↦
      if h : A.definedOver ∧ (A.domain (extendVec j.toRingHom z)).Finite then
        if i = 0 then finitePhaseSpectrum j A h.1 z ψ h.2 else 0
      else seed.eigenvalues A ψ j z i
    weightRank := fun A ψ z i w ↦
      if A.definedOver ∧ (A.domain z).Finite then
        if i = 0 ∧ w = 0 then (A.domain z).ncard else 0
      else seed.weightRank A ψ z i w}

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
  {m n : ℕ} (A : Phase k m n) (ψ : AddChar k ℂ) (j : E →ₐ[k] Alg k) (z : Vec E m)

/-- The pointwise part of the original WEIL2 signature, with the same degree
range, signs and integer weights. -/
def phaseTraceAt (H : EtaleData) : Prop :=
  let t := extendVec j.toRingHom z
  (∀ i, (H.eigenvalues A ψ j z i).card = H.rank A ψ t i ∧
    (∀ α ∈ H.eigenvalues A ψ j z i, ∃ w : ℤ, w ≤ i ∧ ‖α‖ = residueSize E ^ ((w:ℝ)/2)) ∧
    (∀ w : ℤ, H.weightRank A ψ t i w =
      ((H.eigenvalues A ψ j z i).filter (fun α ↦ ‖α‖ = residueSize E ^ ((w:ℝ)/2))).card) ∧
    (2*n < i → H.rank A ψ t i = 0)) ∧
  extensionSum A j ψ z = ∑ i ∈ Finset.range (2*n+1), (-1:ℂ)^i * (H.eigenvalues A ψ j z i).sum

private theorem residueWeight_identity (w : ℤ) (h : 1 = residueSize E ^ ((w:ℝ)/2)) : w = 0 := by
  have q : (1:ℝ) < residueSize E := by
    change (1 : ℝ) < (Fintype.card E : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := E)
  have eq := (Real.rpow_right_inj (zero_lt_one.trans q) q.ne').mp
    (h.symm.trans (Real.rpow_zero (residueSize E)).symm)
  exact_mod_cast (show (w:ℝ) = 0 by linarith)

variable (ι : Coeff →+* ℂ)
local notation "base" => (withFinitePhaseSpectra seed).withBettiGraphRanks ι
local notation "H" => (base).withGeometricRanks ι
local notation "t" => extendVec j.toRingHom z
local notation "S" => A.domain (t)

/-- All clauses of WEIL2 on a finite fibre, with the compact ranks of the
existing open, constructible and Kummer models and the original extension sum. -/
theorem finitePhase_traceAndWeights (desc : A.definedOver) (finite : (S).Finite)
    {b : ℕ} (size : A.bounded b) (odd : ringChar k ≠ 2) : phaseTraceAt A ψ j z (H) := by
  let spec := finitePhaseSpectrum j A desc z ψ finite
  have eig0 : (H).eigenvalues A ψ j z 0 = spec := by
    change (withFinitePhaseSpectra seed).eigenvalues A ψ j z 0 = _
    simp only [withFinitePhaseSpectra,dite_eq_left (And.intro desc finite),ite_true,spec]
  have eigS (d : ℕ) : (H).eigenvalues A ψ j z (d+1) = 0 := by
    change (withFinitePhaseSpectra seed).eigenvalues A ψ j z (d+1) = _
    simp only [withFinitePhaseSpectra,dite_eq_left (And.intro desc finite),Nat.succ_ne_zero,ite_false]
  have wr (i : ℕ) (w : ℤ) : (H).weightRank A ψ (t) i w = if i = 0 ∧ w = 0 then (S).ncard else 0 := by
    change (withFinitePhaseSpectra seed).weightRank A ψ (t) i w = _
    exact ite_eq_left (And.intro desc finite)
  have rank0 := geometricRanks_finiteFibre_zero (base) ι A size (t) finite odd ψ
  have rankS := geometricRanks_finiteFibre_positive (base) ι A size (t) finite odd ψ
  have card := finitePhaseSpectrum_card j A desc z ψ finite
  have pure (α : ℂ) (hα : α ∈ spec) := finitePhaseSpectrum_pure j A desc z ψ finite α hα
  constructor
  · intro i
    cases i with
    | zero =>
      rw [eig0,rank0]
      refine ⟨card,fun α mem ↦ ⟨0,le_rfl,by simpa using pure α mem⟩,?_,by omega⟩
      intro w
      rw [wr]
      by_cases zero : w = 0
      · subst w
        simp only [Int.cast_zero,zero_div,Real.rpow_zero,eq_self, true_and,ite_true]
        rw [(Multiset.filter_eq_self.mpr pure),card]
      · have none : spec.filter (fun α ↦ ‖α‖ = residueSize E ^ ((w:ℝ)/2)) = 0 :=
          Multiset.filter_eq_nil.mpr (fun α mem eq ↦ zero (residueWeight_identity w ((pure α mem).symm.trans eq)))
        simp [zero,none]
    | succ i =>
      rw [eigS,rankS]
      exact ⟨rfl,by simp,fun w ↦ by rw [wr]; simp,fun _ ↦ rfl⟩
  · rw [Finset.sum_eq_single 0, eig0,pow_zero,one_mul]
    · exact finitePhaseSpectrum_trace j A desc z ψ finite odd size
    · intro i _ hi
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [eigS,Multiset.sum_zero,mul_zero]
    · simp

/-- The remaining Deligne input is the same pointwise assertion restricted
to infinite geometric fibres of the original bounded phase. -/
def InfinitePhaseTrace (D : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (m n : ℕ) (A : Phase k m n) (ψ : AddChar k ℂ),
    ringChar k ≠ 2 → A.definedOver → (∃ b, A.bounded b) → ψ ≠ 1 →
    ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
      (j : E →ₐ[k] Alg k) (z : Vec E m), (A.domain (extendVec j.toRingHom z)).Infinite →
      phaseTraceAt A ψ j z D

theorem traceAndWeights_iff_infinitePhase :
    Claim.traceAndWeights (H) ↔ InfinitePhaseTrace (H) := by
  constructor
  · intro all k _ _ m n A ψ odd desc size nt E _ _ _ _ j z _
    exact all k m n A ψ odd desc size nt E j z
  · intro inf k _ _ m n A ψ odd desc size nt E _ _ _ _ j z
    by_cases finite : (A.domain (extendVec j.toRingHom z)).Finite
    · obtain ⟨b,hb⟩ := size
      exact finitePhase_traceAndWeights seed A ψ j z ι desc finite hb odd
    · exact inf k m n A ψ odd desc size nt E j z finite

end DimensionGrowth.Deligne
