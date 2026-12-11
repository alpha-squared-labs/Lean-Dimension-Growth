/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneAffineFibreTrace
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePhaseDeckRealization

/-! Frobenius traces and weights on complete affine-linear fibres in arbitrary dimension in the
shared realization. The weight multiplicity is independent of the finite field over which a
geometric parameter is evaluated. -/
@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
    {p n : ℕ} (A : Phase k p n) (ψ : AddChar k ℂ) (j : E →ₐ[k] Alg k) (z : Vec E p)
local notation "t" => extendVec j.toRingHom z
def affineTopRoot : ℂ :=
  (Fintype.card E : ℂ)^n * extendChar ψ (geometricValue j (A.value (t) 0))

omit [Fintype k] in
theorem affineTopRoot_weight :
    ‖affineTopRoot A ψ j z‖ = residueSize E ^ (((2*n : ℕ) : ℝ)/2) := by
  simp only [affineTopRoot,norm_mul,norm_pow,AddChar.norm_apply,mul_one,Complex.norm_natCast]
  rw [show (((2*n : ℕ) : ℝ)/2) = n by push_cast; ring,Real.rpow_natCast]
  rfl

omit [Fintype k] in
private theorem affineWeight_unique (w : ℤ)
    (eq : ‖affineTopRoot A ψ j z‖ = residueSize E^((w : ℝ)/2)) : w = 2*(n : ℤ) := by
  have size : 1 < residueSize E := by
    change (1 : ℝ) < (Fintype.card E : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := E)
  rw [affineTopRoot_weight] at eq
  have e := (Real.rpow_right_inj (zero_lt_one.trans size) size.ne').mp eq
  push_cast at e
  exact_mod_cast (show (w : ℝ) = 2*n by linarith)

def withAffineFibreSpectra (seed : EtaleData) : EtaleData :=
  {seed with
    eigenvalues := fun {_k _E} _ _ _ _ _ _ {_p n} A ψ j z i ↦
      if UnitAffineFibre A (extendVec j.toRingHom z) then
        if affineSlope A (extendVec j.toRingHom z) = 0 ∧ i = 2*n then {affineTopRoot A ψ j z} else 0
      else seed.eigenvalues A ψ j z i
    weightRank := fun {_k} _ _ {_p n} A ψ z i w ↦
      if UnitAffineFibre A z then
        if (affineSlope A z = 0 ∧ i = 2*n) ∧ w = 2*(n : ℤ) then 1 else 0
      else seed.weightRank A ψ z i w }

variable (seed : EtaleData) (ι : EllipticArtinSchreier.Coeff →+* ℂ)
local notation "base" => (withFinitePhaseSpectra (withAffineFibreSpectra seed)).withBettiGraphRanks ι
local notation "H" => (base).withGeometricRanks ι

theorem affineFibre_traceAndWeights (inf : (A.domain (t)).Infinite) (desc : A.definedOver)
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (aff : UnitAffineFibre A (t)) : phaseTraceAt A ψ j z (H) := by
  let u := affineTopRoot A ψ j z
  let active (i : ℕ) := affineSlope A (t) = 0 ∧ i = 2*n
  have no : ¬ (A.definedOver ∧ (A.domain (t)).Finite) := fun h ↦ inf h.2
  have eig (i : ℕ) : (H).eigenvalues A ψ j z i = if active i then {u} else 0 := by
    change (withFinitePhaseSpectra (withAffineFibreSpectra seed)).eigenvalues A ψ j z i = _
    simp only [withFinitePhaseSpectra,withAffineFibreSpectra,dite_eq_right no,ite_eq_left aff,u,active]
  have rank (i : ℕ) : (H).rank A ψ (t) i = if active i then 1 else 0 :=
    unitAffineFibre_rank A (t) aff (base) ι odd ψ nt i
  have wr (i : ℕ) (w : ℤ) : (H).weightRank A ψ (t) i w =
      if active i ∧ w = 2*(n : ℤ) then 1 else 0 := by
    change (withFinitePhaseSpectra (withAffineFibreSpectra seed)).weightRank A ψ (t) i w = _
    simp only [withFinitePhaseSpectra,withAffineFibreSpectra,ite_eq_right no,ite_eq_left aff,active]
  constructor
  · intro i
    rw [eig,rank]
    by_cases a : active i
    · rw [ite_eq_left a,ite_eq_left a]
      have hi := a.2
      refine ⟨rfl,?_,?_,by omega⟩
      · intro α hα
        obtain rfl := Multiset.mem_singleton.mp hα
        refine ⟨2*(n : ℤ),by omega,?_⟩
        simpa only [Nat.cast_mul,Nat.cast_ofNat,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using affineTopRoot_weight A ψ j z
      · intro w
        rw [wr]
        by_cases eq : w = 2*(n : ℤ)
        · subst w
          have wt : ‖u‖ = residueSize E^(((2*(n : ℤ) : ℤ) : ℝ)/2) := by
            simpa only [Nat.cast_mul,Nat.cast_ofNat,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using affineTopRoot_weight A ψ j z
          rw [ite_eq_left ⟨a,rfl⟩,Multiset.filter_singleton,ite_eq_left wt]
          rfl
        · have ne : ¬ ‖u‖ = residueSize E^((w : ℝ)/2) := fun h ↦ eq (affineWeight_unique A ψ j z w h)
          rw [ite_eq_right (fun h ↦ eq h.2),Multiset.filter_singleton,ite_eq_right ne]
          rfl
    · rw [ite_eq_right a,ite_eq_right a]
      refine ⟨rfl,by simp,?_,fun _ ↦ rfl⟩
      intro w
      rw [wr,ite_eq_right (fun h ↦ a h.1)]
      rfl
  · simp_rw [eig]
    rw [unitAffineFibre_extensionSum A j z ψ desc aff nt,Finset.sum_eq_single (2*n)]
    · have sign : (-1 : ℂ)^(2*n) = 1 := (even_two_mul n).neg_one_pow
      rw [sign,one_mul]
      by_cases zero : affineSlope A (t) = 0
      · rw [ite_eq_left zero,ite_eq_left (show active (2*n) from ⟨zero,rfl⟩),Multiset.sum_singleton]
        rfl
      · rw [ite_eq_right zero,ite_eq_right (show ¬active (2*n) from fun h ↦ zero h.1),Multiset.sum_zero]
    · intro i _ hi
      simp [active,hi]
    · simp

/-- General deck comparison is needed only away from the two computed
branches. Unit affine fibres may occur inside a nonlinear family. -/
def RemainingPhaseDeckModels (D : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (m n : ℕ) (A : Phase k m n) (ψ : AddChar k ℂ),
    ringChar k ≠ 2 → ∀ desc : A.definedOver, (∃ b, A.bounded b) → ψ ≠ 1 →
    ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
      (j : E →ₐ[k] Alg k) (z : Vec E m), (A.domain (extendVec j.toRingHom z)).Infinite →
      ¬ UnitAffineFibre A (extendVec j.toRingHom z) → Nonempty (PhaseDeckRealization j A desc z ι ψ D)

theorem traceAndWeights_of_remainingDeckModels (models : RemainingPhaseDeckModels ι (H)) : Claim.traceAndWeights (H) := by
  apply (traceAndWeights_iff_infinitePhase (withAffineFibreSpectra seed) ι).mpr
  intro k _ _ m n A ψ odd desc size nt E _ _ _ _ j z inf
  by_cases aff : UnitAffineFibre A (extendVec j.toRingHom z)
  · exact affineFibre_traceAndWeights A ψ j z seed ι inf desc odd nt aff
  · obtain ⟨b,bound⟩ := size
    exact phaseTraceAt_of_deckRealization j A desc z ι ψ (withAffineFibreSpectra seed) odd bound
      (models k m n A ψ odd desc ⟨b,bound⟩ nt E j z inf aff).some

end DimensionGrowth.Deligne
