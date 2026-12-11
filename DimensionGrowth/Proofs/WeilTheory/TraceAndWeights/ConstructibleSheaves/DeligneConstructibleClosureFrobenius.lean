/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleAffineWeights
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.AlgebraicClosureIndependence

/-! The arithmetic compact tower has the same canonical Frobenius in
any algebraic closure of the residue field, also for cut coefficients. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier BettiPhaseGraph EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable {k F K L : Type} [Field k] [Fintype k] [Field F] [Fintype F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] {X : Scheme.{0}} (f : X ⟶ Spec (.of F)) (J : CompactificationOf (Over.mk f))
    (σ : K ≃ₐ[F] L) (d : ℤ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (Integral k) X)
local notation "Λ₀" => Integral k
local notation "H" Ω:arg => compactSupportSheafCohomology (Λ₀) f J Ω d
local notation "sp" => stacksCharacterLimit ι ψ
local notation "e₀" => compactSupportSheafCohomologyAlgEquivIso (Λ₀) f J σ d

def stacksClosureFrobeniusIso : (sp).obj (D ⋙ (H L)) ≅ (sp).obj (D ⋙ (H K)) :=
  (sp).mapIso (Functor.isoWhiskerLeft D (e₀))
local notation "e" => stacksClosureFrobeniusIso f J σ d ι ψ D
variable (p q : ℕ) [Fact p.Prime] [CharP F p] (card : Fintype.card F = p^q)
local notation "Fr" Ω:arg => Functor.whiskerLeft D (compactSupportSheafFrobenius (Λ₀) f J Ω p q card d)

theorem stacksClosureFrobeniusIso_commutes : (sp).map (Fr L) ≫ (e).hom = (e).hom ≫ (sp).map (Fr K) := by
  have h : (Fr L) ≫ (Functor.isoWhiskerLeft D (e₀)).hom = (Functor.isoWhiskerLeft D (e₀)).hom ≫ (Fr K) :=
    NatTrans.ext (funext fun n ↦ NatTrans.congr_app (compactSupportSheafCohomologyAlgEquivIso_hom_frobenius
      (Λ₀) f J σ p q card d) (D.obj n))
  exact ((sp).map_comp _ _).symm.trans (((sp).congr_map h).trans ((sp).map_comp _ _))

include σ in
/-- Equality of characteristic polynomials, hence of all multiplicities,
all powers' traces, and weights for arbitrary arithmetic coefficient towers. -/
theorem stacksClosureFrobenius_charpoly [Module.Finite Coeff ((sp).obj (D ⋙ (H L)))]
    [Module.Finite Coeff ((sp).obj (D ⋙ (H K)))] :
    ((sp).map (Fr L)).hom.charpoly = ((sp).map (Fr K)).hom.charpoly := by
  let E := (e).toLinearEquiv
  have cj : E.conj ((sp).map (Fr L)).hom = ((sp).map (Fr K)).hom := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := E.surjective x
    change E (((sp).map (Fr L)).hom (E.symm (E y))) = ((sp).map (Fr K)).hom (E y)
    rw [E.symm_apply_apply]
    exact ConcreteCategory.congr_hom (stacksClosureFrobeniusIso_commutes f J σ d ι ψ D p q card) y
  rw [← cj,LinearEquiv.charpoly_conj]

section Affine
variable {A Ω : Type} [Field Ω] [Algebra F Ω] [closure : IsAlgClosure F Ω]
    [CommRing A] [Nontrivial A] [Algebra k A] [Algebra F A] [Algebra.FiniteType F A]
    (r s : A) (unit : IsUnit s) (two : IsUnit (2:A)) (odd : ringChar k ≠ 2)
    (C : CompactificationOf (Over.mk (Spec.algebraMap F A))) (hp : 2 ≠ p)
local notation "v" => Spec.algebraMap F A
local notation "T" => signedTower (k := k) r s (KummerSign.cover_finiteEtale s unit two).1
local notation "lift" => sheafCompose (Spec (.of A)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ₀))
local notation "real" fld:arg => stacksTowerRealization (Ω := fld) (v) C d ι ψ
local notation "Fr₀" fld:arg => stacksTowerFrobenius (Ω := fld) (v) C d ι ψ p q card

include hp odd closure in
theorem affineSignedStacksFrobenius_weights_of_closure :
    ∃ _ : Module.Finite Coeff ((real Ω).obj (T)), ∀ z : ℂ, (((Fr₀ Ω).app (T)).hom.charpoly.map ι).IsRoot z →
      ∃ n : ℤ, n ≤ d ∧ IsAlgebraic ℚ z ∧ ‖z‖ = (Fintype.card F : ℝ)^((n:ℝ)/2) := by
  let h := IsAlgClosure.equiv F (Alg F) Ω
  obtain ⟨fin,bound⟩ := affineSignedStacksFrobenius_weights ι ψ r s unit two odd C d p q card hp
  let iso := stacksClosureFrobeniusIso (v) C h d ι ψ ((T) ⋙ (lift))
  have : Module.Finite Coeff ((sp).obj (((T) ⋙ (lift)) ⋙ compactSupportSheafCohomology (Λ₀) (v) C (Alg F) d)) := fin
  have finΩ : Module.Finite Coeff ((sp).obj (((T) ⋙ (lift)) ⋙ compactSupportSheafCohomology (Λ₀) (v) C Ω d)) := Module.Finite.equiv iso.toLinearEquiv.symm
  have : Module.Finite Coeff ((real Ω).obj (T)) := finΩ
  refine ⟨inferInstance,fun z hz ↦ bound z ?_⟩
  have eq := stacksClosureFrobenius_charpoly (v) C h d ι ψ ((T) ⋙ (lift)) p q card
  change ((Fr₀ Ω).app (T)).hom.charpoly = ((Fr₀ (Alg F)).app (T)).hom.charpoly at eq
  rwa [← eq]
end Affine
end DimensionGrowth.Deligne
