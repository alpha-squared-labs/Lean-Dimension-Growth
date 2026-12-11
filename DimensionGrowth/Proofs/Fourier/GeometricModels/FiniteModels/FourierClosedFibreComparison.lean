/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierClosedInjectiveLift
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierClosedFibreThickenings

/-! Closed-fibre comparison on finite projective-line models for any fixed exponent. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open Stacks.EtaleCohomology Stacks.Cohomology.ZModSheaf EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable (k : Type) [Field k] {V : Scheme.{0}}
    (t : V ⟶ projectiveLine (Polynomial k)) [IsFinite t]
local notation "g" => (projectiveLine (Polynomial k) ↘ Spec (.of (Polynomial k)))
local notation "Y" b:arg => pullback b (t ≫ (g))
local notation "p" b:arg => pullback.fst b (t ≫ (g))

/-- Object lifting for finite étale covers on the finite, finitely presented
models implies closed-fibre comparison in every degree, for every abelian
sheaf of a fixed positive exponent. The residue field is arbitrary. -/
theorem fourierFiniteProperModel_comparison_of_coverLifting (R : Type) [CommRing R] [HenselianLocalRing R]
    (b : Spec (.of R) ⟶ Spec (.of (Polynomial k)))
    (lifts : ∀ {T : Scheme.{0}} (f : T ⟶ (Y b)) [IsFinite f], FinitePresentation f →
      (finiteEtaleBaseChange (pullback.fst f (closedFibreInclusion R (p b)))).EssSurj)
    (m : ℕ) [NeZero m] (q : ℕ) (F : Sheaf (Y b).smallEtaleTopology AddCommGrpCat.{1})
    (ann : m • 𝟙 F = 0) :
    Function.Bijective (etaleCohomologyRestrictionMap.{0,0,1} (closedFibreInclusion R (p b)) F q) := by
  apply bijective_etaleCohomologyRestrictionMap_closedFibre_of_injective R (p b) m _ q F
    (by simpa only [natCast_zsmul] using ann)
  intro I inj n pos
  by_cases one : n = 1
  · subst n
    exact subsingleton_H_one_closedFibre_of_injective_of_finiteEtaleLift R (p b) m
      (fourierClosedFibre_finiteEtaleEquivalence_of_coverLifting R (p b) lifts) I
  · exact fourierFiniteProperModel_closedHigher_injective k t R b m I n (by omega)

/-- For a complete Noetherian local base, algebraization of finite
algebras on each finite, finitely presented model supplies the covering
hypothesis and hence all comparison maps. -/
theorem fourierFiniteProperModel_completeComparison_of_algebraization (R : Type) [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (b : Spec (.of R) ⟶ Spec (.of (Polynomial k)))
    (alg : ∀ {T : Scheme.{0}} (f : T ⟶ (Y b)) [IsFinite f], FinitePresentation f →
      AdicFiniteAlgebraAlgebraization R (IsLocalRing.maximalIdeal R) (f ≫ (p b)))
    (m : ℕ) [NeZero m] (q : ℕ) (F : Sheaf (Y b).smallEtaleTopology AddCommGrpCat.{1}) (ann : m • 𝟙 F = 0) :
    Function.Bijective (etaleCohomologyRestrictionMap.{0,0,1} (closedFibreInclusion R (p b)) F q) := by
  have : HenselianLocalRing R := henselianLocalRing_of_isAdicComplete_maximalIdeal R
  apply fourierFiniteProperModel_comparison_of_coverLifting k t R b _ m q F ann
  intro T f _ fp
  change (finiteEtaleBaseChange (pullback.fst f (pullback.fst (p b) (residueFieldPoint R)))).EssSurj
  rw [← pullbackRightPullbackFstIso_hom_fst (p b) (residueFieldPoint R) f]
  exact essSurj_finiteEtaleBaseChange_comp_of_isIso _ _
    (essSurj_finiteEtaleBaseChange_of_adicFiniteAlgebraAlgebraization R (IsLocalRing.maximalIdeal R)
      (f ≫ (p b)) (alg f fp))

end DimensionGrowth
