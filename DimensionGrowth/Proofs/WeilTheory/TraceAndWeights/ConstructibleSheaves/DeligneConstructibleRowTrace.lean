/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleRowSelection

/-! The finite-extension phase sum, with the canonical parameter and
both original polynomial representatives, equals the support-row recursion. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
open scoped Classical
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    {m n : ℕ} (j : E →ₐ[k] Alg k) (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
local notation "Ω₀" => Alg k
local notation "t₀" => extendVec j.toRingHom z
local notation "F₀" => ↥(parameterResidueField (t₀))
local notation "S" => A.domain (t₀)
local notation "V" => vanishingIdeal (Ω₀) (S)
local notation "φ" => MvPolynomial.map (σ := Fin n) (algebraMap (F₀) (Ω₀))
local notation "rows" => canonicalSupportRows (F₀) (S) (n+1)
local notation "rat" => {x : Vec E n // extendVec j.toRingHom x ∈ (S)}

include desc in
/-- Any common starting ideal whose equations hold on the support is
allowed, including its descended reduced closure and the zero ideal. -/
theorem residueSupportRows_extensionSum_of_ideal
    (M : ConstructiblePhaseModel (k := k) (S) (A.value (t₀))) (U : ConstructiblePhaseModel (k := k) (S) (A.unit (t₀)))
    (P Q : Poly (F₀) n) (hP : Ideal.Quotient.mk (V) ((φ) P) = M.phase) (hQ : Ideal.Quotient.mk (V) ((φ) Q) = U.phase)
    (I : Ideal (Poly (F₀) n)) (eqs : I ≤ residueClosureIdeal A (t₀)) (odd : ringChar k ≠ 2) {b : ℕ} (bound : A.bounded b) (ψ : AddChar k ℂ) :
    letI := (parameterFieldEmbedding j z).toRingHom.toAlgebra
    extensionSum A j ψ z = polynomialRowsProjectedCount j P Q ψ I (rows) := by
  let := (parameterFieldEmbedding j z).toRingHom.toAlgebra
  let θ : E →ₐ[F₀] Ω₀ := { j.toRingHom with commutes' := parameterFieldEmbedding_commutes j z }
  have values (x : rat) := And.intro (residuePrincipal_eval_value A (t₀) θ M P hP x.val x.property)
    (residuePrincipal_eval_value A (t₀) θ U Q hQ x.val x.property)
  rw [extensionSum_projectedValueAt j P Q ψ A desc z odd bound values,polynomialRowsProjectedCount_sum]
  apply Finset.sum_congr rfl
  intro x _
  have mem : polynomialRowsAccept x (rows) ↔ extendVec j.toRingHom x ∈ (S) := residueRows_pointTest A (t₀) θ x desc bound
  have h : (extendVec j.toRingHom x ∈ S) ↔ (∀ f ∈ I, aeval x f = 0) ∧ aeval x Q ≠ 0 ∧ polynomialRowsAccept x (rows) := by
    refine ⟨fun hx ↦ ⟨?_,?_,mem.mpr hx⟩,fun h ↦ mem.mp h.2.2⟩
    · intro f hf
      apply θ.injective
      rw [map_zero]
      have vanish : (φ) f ∈ (V) := by
        rw [← residueClosureIdeal_map A (t₀) desc]
        exact Ideal.mem_map_of_mem _ (eqs hf)
      exact (residuePolynomial_eval (t₀) θ x f).symm.trans ((mem_vanishingIdeal_iff.mp vanish) _ hx)
    · intro eq
      have v := (values ⟨x,hx⟩).2
      apply phaseFibre_unit_ne_zero j A z bound ⟨_,hx⟩
      rw [eq,map_zero] at v
      exact v.symm
  exact if_congr h rfl rfl

include desc in
theorem residueSupportRows_extensionSum
    (M : ConstructiblePhaseModel (k := k) (S) (A.value (t₀))) (U : ConstructiblePhaseModel (k := k) (S) (A.unit (t₀)))
    (P Q : Poly (F₀) n) (hP : Ideal.Quotient.mk (V) ((φ) P) = M.phase) (hQ : Ideal.Quotient.mk (V) ((φ) Q) = U.phase)
    (odd : ringChar k ≠ 2) {b : ℕ} (bound : A.bounded b) (ψ : AddChar k ℂ) :
    letI := (parameterFieldEmbedding j z).toRingHom.toAlgebra
    extensionSum A j ψ z = polynomialRowsProjectedCount j P Q ψ (residueClosureIdeal A (t₀)) (rows) :=
  residueSupportRows_extensionSum_of_ideal j A desc z M U P Q hP hQ _ le_rfl odd bound ψ

end DimensionGrowth.Deligne
