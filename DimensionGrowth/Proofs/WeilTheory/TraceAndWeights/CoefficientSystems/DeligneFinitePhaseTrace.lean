/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePhaseCharacterSections

/-! Trace and weight of geometric Frobenius on the signed Artin–Schreier
sections over a finite geometric phase fibre, for every embedded extension. -/
@[expose] public noncomputable section
open scoped Classical
set_option quotPrecheck false
namespace DimensionGrowth.Deligne
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (j : E →ₐ[k] Alg k) {m n : ℕ} (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
local notation "t" => extendVec j.toRingHom z
local notation "S" => A.domain (t)
local notation "P" => phaseFibrePermutation j A desc z
local notation "c" ψ:arg => phaseFrobeniusMultiplier j A desc z ψ
local notation "T" ψ:arg => weightedPermutation (P) (c ψ)
local notation "fixedPts" => {x : ↥(S) // (P) x = x}
local notation "ratPts" => {y : Vec E n // extendVec j.toRingHom y ∈ (S)}

omit [Fintype k] [Fintype E] in
theorem phaseFibre_unit_ne_zero {b : ℕ} (size : A.bounded b) (x : ↥(S)) :
    A.unit (t) x.val ≠ 0 := by
  have belongs : Fin.append (t) x.val ∈ joint A.domain := by simpa [joint,front,back] using x.property
  simpa using size.2.2.2.2.2 (Fin.append (t) x.val) belongs

private theorem sumIteSubtype {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p] (f : I → ℂ) :
    (∑ x : I, if p x then f x else 0) = ∑ x : Subtype p, f x.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) f

/-- The characteristic polynomial here uses the linear pullback on the
character space of the original pair of covers. -/
def finitePhaseSpectrum (ψ : AddChar k ℂ) (finite : (S).Finite) : Multiset ℂ :=
  let := finite.fintype
  (T ψ).charpoly.roots

omit [Fintype E] in
theorem phaseCharacterSections_finite (ψ : AddChar k ℂ) (finite : (S).Finite)
    (odd : ringChar k ≠ 2) {b : ℕ} (size : A.bounded b) : Module.Finite ℂ (phaseCharacterSections j A z ψ) := by
  let := finite.fintype
  exact Module.Finite.equiv (phaseSectionEvaluation j A z ψ (Ring.two_ne_zero
    (by rwa [← Algebra.ringChar_eq k (Alg k)])) (phaseFibre_unit_ne_zero j A z size)).symm

theorem finitePhaseSpectrum_sections (ψ : AddChar k ℂ) (finite : (S).Finite)
    (odd : ringChar k ≠ 2) {b : ℕ} (size : A.bounded b) :
    letI := phaseCharacterSections_finite j A z ψ finite odd size
    finitePhaseSpectrum j A desc z ψ finite = (phaseSectionFrobenius j A desc z ψ).charpoly.roots := by
  let := finite.fintype
  let e := phaseSectionEvaluation j A z ψ (Ring.two_ne_zero (by rwa [← Algebra.ringChar_eq k (Alg k)]))
    (phaseFibre_unit_ne_zero j A z size)
  let := phaseCharacterSections_finite j A z ψ finite odd size
  have eq : e.conj (phaseSectionFrobenius j A desc z ψ) = (T ψ) := by
    apply LinearMap.ext
    intro f
    funext x
    obtain ⟨v,rfl⟩ := e.surjective f
    change e (phaseSectionFrobenius j A desc z ψ (e.symm (e v))) x = _
    rw [e.symm_apply_apply]
    exact congrFun (phaseSectionFrobenius_evaluate j A desc z ψ _ _ v) x
  change (T ψ).charpoly.roots = _
  rw [←eq,e.charpoly_conj]

theorem finitePhaseSpectrum_card (ψ : AddChar k ℂ) (finite : (S).Finite) :
    (finitePhaseSpectrum j A desc z ψ finite).card = (S).ncard := by
  let := finite.fintype
  change (T ψ).charpoly.roots.card = _
  rw [IsAlgClosed.card_roots_eq_natDegree,LinearMap.charpoly_natDegree,Module.finrank_pi,Set.ncard_eq_toFinset_card',Set.toFinset_card]

theorem finitePhaseSpectrum_pure (ψ : AddChar k ℂ) (finite : (S).Finite) (α : ℂ)
    (mem : α ∈ finitePhaseSpectrum j A desc z ψ finite) : ‖α‖ = 1 := by
  let := finite.fintype
  exact weightedPermutation_root_norm (P) (c ψ) (phaseFrobeniusMultiplier_norm j A desc z ψ) mem

/-- The local trace sum on geometric points fixed by Frobenius, with no
finiteness assumption on the full geometric fibre. -/
theorem extensionSum_eq_fixedMultipliers (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
    {b : ℕ} (size : A.bounded b) :
    extensionSum A j ψ z = ∑ y : ratPts, (c ψ) ((phaseFibreFixedEquiv j A desc z).symm y).val := by
  let yv (y : Vec E n) := extendVec j.toRingHom y
  let val (y : Vec E n) := geometricValue j (A.value (t) (yv y))
  let unit (y : Vec E n) := geometricValue j (A.unit (t) (yv y))
  let term (y : Vec E n) : ℂ := (quadraticChar E (unit y) : ℂ) * ψ (Algebra.trace k E (val y))
  let e := phaseFibreFixedEquiv j A desc z
  have atPoint (y : ratPts) : (c ψ) (e.symm y).val = term y.val := by
    have eq := phaseFibreFixedEquiv_symm_val j A desc z y
    have hv := phaseFibre_values_descend j A desc z y.val y.property
    have hu : unit y.val ≠ 0 := by
      intro zero
      apply phaseFibre_unit_ne_zero j A z size ⟨_,y.property⟩
      have e₁ : j (unit y.val) = _ := hv.2
      rw [zero,map_zero] at e₁
      exact e₁.symm
    apply phaseFrobeniusMultiplier_fixed j A desc z ψ (by rwa [← Algebra.ringChar_eq k E])
      (e.symm y).val (e.symm y).property (val y.val) (unit y.val)
    · rw [eq]
      exact hv.1
    · rw [eq]
      exact hv.2
    · exact hu
  change (∑ y : Vec E n, if yv y ∈ (S) then term y else 0) = _
  rw [sumIteSubtype]
  exact Finset.sum_congr rfl fun y _ ↦ (atPoint y).symm

theorem finitePhaseSpectrum_trace (ψ : AddChar k ℂ) (finite : (S).Finite) (odd : ringChar k ≠ 2)
    {b : ℕ} (size : A.bounded b) :
    extensionSum A j ψ z = (finitePhaseSpectrum j A desc z ψ finite).sum := by
  let := finite.fintype
  let e := phaseFibreFixedEquiv j A desc z
  rw [extensionSum_eq_fixedMultipliers j A desc z ψ odd size]
  change _ = (T ψ).charpoly.roots.sum
  rw [← Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _),weightedPermutation_trace,sumIteSubtype]
  exact Equiv.sum_comp e.symm (fun x : fixedPts ↦ (c ψ) x.val)

end DimensionGrowth.Deligne
