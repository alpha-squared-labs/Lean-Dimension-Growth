/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneFinitePhaseRealization
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueFibreWeights
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveDualTraceConjugationMultiset

/-! On finite geometric fibres the signed character sections are the same over
every extension of the parameter field. Arithmetic points and both roots on
their covers move by the corresponding power of a single Frobenius. -/
public noncomputable section
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (j : E →ₐ[k] Alg k) {m n : ℕ} (A : Phase k m n) (desc : A.definedOver) (z : Vec E m) (ψ : AddChar k ℂ)
local notation "t" => extendVec j.toRingHom z
local notation "F" => parameterResidueField (t)
local notation "z₀" => residueParameter (t)
local notation "S" => ↥(A.domain (t))
local notation "T" => phaseSectionFrobenius j A desc z ψ
local notation "T₀" => phaseSectionFrobenius (F).val A desc (z₀) ψ

private theorem phaseSection_power_apply (d : ℕ) (f : phaseCharacterSections j A z ψ) :
    ∀ (x y : S) (a : Fibre k (A.value (t) x.val)) (b : {v : Alg k // v^2 = A.unit (t) x.val})
      (u : Fibre k (A.value (t) y.val)) (v : {v : Alg k // v^2 = A.unit (t) y.val}),
    (∀ s, y.val s = (x.val s)^((Fintype.card E)^d)) →
    u.val = a.val^((Fintype.card E)^d) → v.val = b.val^((Fintype.card E)^d) →
    (((T)^d) f).val x a b = f.val y u v := by
  induction d with
  | zero =>
    intro x y a b u v xy au bv
    obtain rfl : y = x := Subtype.ext (funext (fun s ↦ by simpa using xy s))
    obtain rfl : u = a := Subtype.ext (by simpa using au)
    obtain rfl : v = b := Subtype.ext (by simpa using bv)
    rfl
  | succ d ih =>
    intro x y a b u v xy au bv
    rw [pow_succ', mul_apply_eq_comp]
    apply ih (phaseFibrePermutation j A desc z x) y (phaseRootFrobenius j A desc z x a)
      (phaseSquareFrobenius j A desc z x b) u v
    · intro s
      change y.val s = ((x.val s) ^ Fintype.card E)^_
      rw [←pow_mul,←pow_succ']
      exact xy s
    · change u.val = (a.val ^ Fintype.card E)^_
      rwa [←pow_mul,←pow_succ']
    · change v.val = (b.val ^ Fintype.card E)^_
      rwa [←pow_mul,←pow_succ']

/-- On the actual finite-fibre character sections, extension of the coordinate
field raises its Frobenius endomorphism to the relative field degree. -/
theorem phaseSectionFrobenius_residuePower :
    (T) = (T₀) ^ parameterExtensionDegree j z := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x a b
  symm
  apply phaseSection_power_apply (F).val A desc (z₀) ψ _ f x (phaseFibrePermutation j A desc z x)
    a b (phaseRootFrobenius j A desc z x a) (phaseSquareFrobenius j A desc z x b)
  all_goals rw [parameterResidue_card_pow j z]; intros; rfl

/-- The complete multiset on the finite geometric fibre, including algebraic
multiplicities, is obtained by powering the single residue-field spectrum. -/
theorem finitePhaseSpectrum_residuePower (finite : (A.domain (t)).Finite) (odd : ringChar k ≠ 2)
    {b : ℕ} (size : A.bounded b) :
    finitePhaseSpectrum j A desc z ψ finite =
      (finitePhaseSpectrum (F).val A desc (z₀) ψ finite).map (·^parameterExtensionDegree j z) := by
  let := phaseCharacterSections_finite j A z ψ finite odd size
  let := phaseCharacterSections_finite (F).val A (z₀) ψ finite odd size
  have eq := phaseSectionFrobenius_residuePower j A desc z ψ
  have hf (β : ℂ) (mem : β ∈ finitePhaseSpectrum j A desc z ψ finite) : β ≠ 0 :=
    norm_pos_iff.mp (by rw [finitePhaseSpectrum_pure j A desc z ψ finite β mem]; norm_num)
  have hg (β : ℂ) (mem : β ∈ (finitePhaseSpectrum (F).val A desc (z₀) ψ finite).map (·^parameterExtensionDegree j z)) : β ≠ 0 := by
    obtain ⟨α,h,rfl⟩ := Multiset.mem_map.mp mem
    exact pow_ne_zero _ (norm_pos_iff.mp (by rw [finitePhaseSpectrum_pure (F).val A desc (z₀) ψ finite α h]; norm_num))
  have same := Stacks.EtaleCohomology.filter_ne_zero_eq_of_forall_sum_map_pow_eq
    (B := finitePhaseSpectrum j A desc z ψ finite) (A := (finitePhaseSpectrum (F).val A desc (z₀) ψ finite).map (·^parameterExtensionDegree j z)) (by
      intro e _
      rw [finitePhaseSpectrum_sections j A desc z ψ finite odd size,
        finitePhaseSpectrum_sections (F).val A desc (z₀) ψ finite odd size]
      simp only [Multiset.map_map,Function.comp_def,←pow_mul]
      rw [← Stacks.EtaleCohomology.trace_pow_eq_sum_roots_pow,← Stacks.EtaleCohomology.trace_pow_eq_sum_roots_pow]
      rw [eq, pow_mul]
      rfl)
  simpa only [Multiset.filter_eq_self.mpr hf,Multiset.filter_eq_self.mpr hg] using same

end DimensionGrowth.Deligne
