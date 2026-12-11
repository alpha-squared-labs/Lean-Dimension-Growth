/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueChart

/-! The residual chart represents precisely the phase domain over each
extension embedding. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {m n : ℕ} (A : Phase k m n) (t : Vec (Alg k) m)
local notation "Ω" => Alg k
local notation "F" => ↥(parameterResidueField t)
local notation "V" => vanishingIdeal Ω (A.domain t)
local notation "φ" => MvPolynomial.map (σ := Fin n) (algebraMap (parameterResidueField t) Ω)
variable {L : Type} [Field L] [Algebra (parameterResidueField t) L]

omit [Fintype k] in
theorem residuePolynomial_eval (j : L →ₐ[F] Ω) (x : Vec L n) (f : Poly F n) :
    eval (extendVec j.toRingHom x) ((φ) f) = j (aeval x f) := by
  have eq : j.comp (aeval x) = aeval (extendVec j.toRingHom x) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,aeval_X]
    rfl
  exact (eval₂_eq_eval_map (algebraMap F Ω) _ f).symm.trans (DFunLike.congr_fun eq.symm f)

/-- A tuple over an extension field lies on the arithmetic chart exactly
when its geometric image lies in the original domain. -/
theorem residuePrincipalPointTest (desc : A.definedOver) (g : Poly F n)
    (principal : ∀ z : zeroLocus Ω (V), z.val ∈ A.domain t ↔ eval z.val ((φ) g) ≠ 0)
    (j : L →ₐ[F] Ω) (x : Vec L n) :
    ((∀ f ∈ residueClosureIdeal A t, aeval x f = 0) ∧ aeval x g ≠ 0) ↔
      extendVec j.toRingHom x ∈ A.domain t := by
  let y := extendVec j.toRingHom x
  have closure : (∀ f ∈ residueClosureIdeal A t, aeval x f = 0) ↔ y ∈ zeroLocus Ω (V) := by
    constructor
    · intro h
      change (V) ≤ RingHom.ker (eval y)
      rw [← residueClosureIdeal_map A t desc]
      apply Ideal.map_le_iff_le_comap.mpr
      intro f hf
      change eval y ((φ) f) = 0
      rw [residuePolynomial_eval t j x f,h f hf,map_zero]
    · intro hy f hf
      apply j.injective
      rw [map_zero]
      change j (aeval x f) = 0
      rw [← residuePolynomial_eval t j x f]
      apply hy
      rw [← residueClosureIdeal_map A t desc]
      exact Ideal.mem_map_of_mem _ hf
  have cut : eval y ((φ) g) ≠ 0 ↔ aeval x g ≠ 0 := by
    rw [residuePolynomial_eval t j x g]
    exact (map_ne_zero_iff j.toRingHom j.injective)
  constructor
  · rintro ⟨h,hg⟩
    exact (principal ⟨y,closure.mp h⟩).mpr (cut.mpr hg)
  · intro h
    let z : zeroLocus Ω (V) := ⟨y,zeroLocus_vanishingIdeal_le _ h⟩
    exact ⟨closure.mpr z.property,cut.mp ((principal z).mp h)⟩

end DimensionGrowth.Deligne
