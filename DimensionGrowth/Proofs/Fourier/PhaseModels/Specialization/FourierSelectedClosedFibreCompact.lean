/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOrderCompactComparison
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedClosedCompact

/-! Restrict the actual selected compact fibre diagram to its closed support
before comparing it with the original polynomial graph. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EtaleCompactSections EtaleLinearHom EllipticArtinSchreier
open KummerSign ArtinSchreierTwist.FiniteCoefficients Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
open scoped ZeroObject
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (r u : A) (T : OpenClosedCut (Spec (.of A))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (et : Algebra.Etale A (Cover u)) (odd : ringChar k ≠ 2)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Λ" => Integral k
local notation "raw" => signedTower (k := k) r u et
local notation "pb" t:arg => arithmeticPullback t (ModuleCat.{0} (Λ))
variable {V Z : Scheme.{0}} (t : V ⟶ Spec (.of A)) {Ω : Type} [Field Ω]
    (f : V ⟶ Spec (.of Ω)) [QuasiCompact f] (K : CompactificationOf (Over.mk f)) (i : ℕ)
local notation "rat" => ModuleCat.extendScalars (specialize k ι ψ)
local notation "up" => ModuleCat.uliftFunctor.{1,0} Coeff
local notation "lhs" => (ModuleCat.extendScalars.{0,0,1} (characterOrder ι ψ).val.toRingHom).obj
  (limit ((selectedOrderDiagram r u T ι ψ et ⋙ etaleModuleInverseImage.{0,0} (O) t) ⋙
    DerivedCategory.Plus.singleFunctor _ (0 : ℤ) ⋙ compactlySupportedCohomologyGroup.{0,0} Ω f K (O) (i : ℤ)))

/-- A closed immersion containing the geometric selected support computes
the original rationalized order fibre via its induced compactification and
the universal integral diagram pulled back along the composite. -/
def selectedOrderCompact_closedIso (c : Z ⟶ V) [IsClosedImmersion c]
    (inside : (T.pull t).support ⊆ Set.range c.base) :
    lhs ≅ (up).obj ((rat).obj (limit ((((raw) ⋙ T.selector (Λ)) ⋙ pb (c ≫ t)) ⋙
      fourierCompactModuleFunctor (K.restrictClosed c).immersion (Λ) i))) := by
  let a := Functor.isoWhiskerLeft (raw) (T.selectorBaseChange t (Λ))
  let H := fourierCompactModuleFunctor K.immersion (Λ) i
  let H' := fourierCompactModuleFunctor (K.restrictClosed c).immersion (Λ) i
  let b := selectedClosedCompactIso c (T.pull t) inside ((raw) ⋙ (pb t)) f K i
  let d := Functor.isoWhiskerLeft ((raw) ⋙ T.selector (Λ)) (arithmeticPullbackComp (ModuleCat.{0} (Λ)) c t).symm
  let e := Functor.isoWhiskerRight a H ≪≫ b ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight a.symm (pb c) ≪≫ d) H'
  exact pulledSelectedOrderCompactIso r u T ι ψ et odd t f K i ≪≫ (up).mapIso ((rat).mapIso (HasLimit.isoOfNatIso e))

omit [QuasiCompact f] in
include odd in
/-- When the actual geometric selector has empty support, the entire
rationalized fibre compact module is zero. -/
theorem selectedOrderCompact_isZero (empty : (T.pull t).support = ∅) : IsZero lhs := by
  let G := ((raw) ⋙ (pb t)) ⋙ (T.pull t).selector (Λ)
  have zero (d : ℕᵒᵖ) : IsZero (G.obj d) := by
    apply geometricStalks_conservative.isZero_iff.mpr
    intro x
    exact ((T.pull t).selector_stalks (Λ) (((raw) ⋙ pb t).obj d) _ (geometricPoint x)).2 (by simp only [empty,Set.mem_empty_iff_false,not_false_eq_true])
  let H := fourierCompactModuleFunctor K.immersion (Λ) i
  let a := Functor.isoWhiskerRight (Functor.isoWhiskerLeft (raw) (T.selectorBaseChange t (Λ))) H
  have z : IsZero (limit (G ⋙ H)) := by
    apply isZero_limit_of_forall_isZero
    intro d
    exact H.map_isZero (zero d)
  exact ((up).map_isZero ((rat).map_isZero z)).of_iso (pulledSelectedOrderCompactIso r u T ι ψ et odd t f K i ≪≫
    (up).mapIso ((rat).mapIso (HasLimit.isoOfNatIso a)))

end DimensionGrowth.Fourier
