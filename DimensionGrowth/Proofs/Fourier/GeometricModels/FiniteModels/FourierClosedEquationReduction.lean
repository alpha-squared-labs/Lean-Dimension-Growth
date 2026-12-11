/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierClosedFamilyGraphFibres
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiReducedPatternPresentation
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiReducedPatternPresentation

/-! Raw closed coefficient fibres and their reduced coordinate algebras.
Nilpotents are retained in the actual cartesian square. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Fourier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

/-- For an arbitrary ideal, replacing its quotient by the reduced quotient
is a finite universal homeomorphism, including for the zero ring. -/
theorem quotientReduction_universalHomeomorphism {R : Type} [CommRing R] (I J : Ideal R) (eqn : I.radical = J) :
    UniversalHomeomorphism (sp (Ideal.Quotient.factor (I.le_radical.trans_eq eqn))) := by
  subst J
  let d := sp (Ideal.Quotient.factor I.le_radical)
  have : IsClosedImmersion d := IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective I.le_radical)
  apply (universalHomeomorphism_iff_integral_universallyInjective_surjective d).mpr
  exact ⟨inferInstance,inferInstance,⟨BettiPhaseGraph.reduction_comap_surjective I⟩⟩

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {n : ℕ}
    (φ : A →ₐ[k] Alg k) (I : Ideal (Poly A n))
local notation "Ω" => Alg k
local notation "sub" => MvPolynomial.map (σ:=Fin n) φ.toRingHom
local notation "Iφ" => I.map (sub)
local notation "R" => Poly Ω n ⧸ (Iφ)
local notation "q₀" => Spec.algebraMap Ω (R)
local notation "π" => (sp (Ideal.Quotient.mk I)) ≫ Spec.algebraMap A (Poly A n)
local notation "p" => sp φ.toRingHom
local notation "a₀" => closedSectionRingMap (sub) I (Iφ) rfl

/-- The exact fibre of the original family before taking radicals. -/
theorem rawClosedFamily_cartesian : IsPullback (sp (a₀)) (q₀) (π) (p) := by
  have ambient := (isPullback_SpecMap_of_isPushout _ _ _ _ (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map φ.toRingHom (Fin n))).flip
  have hq : (sp (Ideal.Quotient.mk (Iφ))) ≫ Spec.algebraMap Ω (Poly Ω n) = (q₀) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [←Spec.map_comp]; rfl
  rw [←hq]
  exact (closedSectionRingMap_cartesian (sub) I (Iφ) rfl).paste_vert ambient

end DimensionGrowth.Fourier
