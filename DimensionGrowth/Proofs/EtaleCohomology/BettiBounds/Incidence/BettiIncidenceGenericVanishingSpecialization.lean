/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceGenericVanishingBinary
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFiniteSpecializationModel

/-! The generic vanishing of one original projective hyperplane row supplies
all of the binary inputs for one arithmetic closed hyperplane. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology Matrix MvPolynomial AlgebraicGeometry.Scheme Stacks.ProjectiveCohomology Topology
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
open BettiIncidenceBaseChange
attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 800000

variable (B : BigEtaleSite.{0}) (S : B.Scheme) [ConnectedSpace S.obj] [IsNoetherian S.obj]
  [adj : ∀ (n : ℕ) (U V : B.Scheme) (g : V ⟶ U), ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
    (ModuleCat.{1} (ZMod (2^(n+1)))) (SmallEtale.topology B U.obj U.property) (SmallEtale.topology B V.obj V.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property), HasWeakSheafify
    ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [shT : ∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B S.obj S.property) (ModuleCat.{1} (ZMod (2^(n+1))))]
  (x₀ : GeometricPoint S.obj) {r : ℕ} (ρ : EtaleFundamentalGroup S.obj x₀ →* GL (Fin r) ℤ_[2]) (hρ : Continuous ρ)
  {A W Z : Scheme.{0}} (a : A ⟶ S.obj) (o : W ⟶ A) [IsOpenImmersion o]
  {d : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Infinite Ω] [NeZero (2:Ω)]
  (k : Type) [Field k] [Fintype k] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
  [IsNoetherian A] [CompactSpace Z] (v : Z ⟶ A) [IsClosedImmersion v]
  (ranges : Set.range o.base = (Set.range v.base)ᶜ)
  (π₀ : A ⟶ Spec (.of Ω)) (total : ℕ) [SmoothOfRelativeDimension (total+1) π₀] [SmoothOfRelativeDimension total (v ≫ π₀)]
  (h : A ⟶ Spec (.of (MvPolynomial (Fin (d+1)) Ω))) [IsSeparated h] [QuasiCompact h] [LocallyOfFinitePresentation h]
  (J : CompactificationOf (Over.mk h))
local notation "F" => representationLAdicSheaf B S x₀ (canonicalFiniteLocallyConstantAbelianSheafEquivalence B S x₀) ρ hρ
local notation "Λ" n:arg => ZMod (2^(n+1))
local notation "pull" R:arg f:arg => etaleModuleInverseImage.{0,0} R f
local notation "M" n:arg => LAdicSheaf.etaleLevel B S 2 (F) n
local notation "g" x:arg => normalizedParameter Ω (fun z ↦ (x z : Ω))

local notation "T" => MvPolynomial (Fin (d+1)) Ω
local notation "P" R:arg => AlgebraicGeometry.Proj (polyGrading R (d+1))
local notation "π" => projModelMap (d+1) (C : Ω →+* T)
local notation "τ" => projModelToSpec T (d+1)
local notation "c" => (incidenceComplement (projectiveIncidence (X : Fin (d+1) → T))).ι
local notation "Hᶜ" => (incidenceComplement (projectiveIncidence (X : Fin (d+1) → T))).toScheme

include J ranges π₀ total shV shT in
/-- For a single normalized projective row, one finite extension and
one closed parameter give the required surjections in all degrees and
at every precision of the original representation. -/
theorem oneRow_exists_closedParameter_sectionModelSurjections_of_pivots
    {U₀ : Scheme} (j : U₀ ⟶ P Ω) [IsOpenImmersion j] (jT : A ⟶ P T) (χ : A ⟶ U₀)
    (sp : IsPullback χ jT j (π)) (z : W ⟶ Hᶜ) (opn : IsPullback o z jT (c))
    (parameter : h = jT ≫ τ) (α : U₀ ⟶ S.obj) (spatial : a = χ ≫ α)
    (pivots : ProjectivePivotExcisionAt Ω d 2) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ ∃ x : Fin (d+1) → L,
      IsClosed ({normalizedClosedPoint k x} : Set (PrimeSpectrum (MvPolynomial (Fin (d+1)) k))) ∧
      ∀ {U V : Scheme.{0}} (s : U ⟶ A) (u : U ⟶ Spec (.of Ω)) [LocallyOfFiniteType u] [QuasiCompact u] [IsSeparated u],
      IsPullback s u h (g x) → ∀ (j : CompactificationOf (Over.mk u)) (sZ : V ⟶ Z) (i : V ⟶ U)
        [LocallyOfFiniteType (i ≫ u)] [QuasiCompact (i ≫ u)] [IsSeparated (i ≫ u)],
      IsPullback sZ (i ≫ u) (v ≫ h) (g x) → ∀ (jZ : CompactificationOf (Over.mk (i ≫ u))), sZ ≫ v = i ≫ s →
      ∀ (a₀ : U ⟶ S.obj), s ≫ a = a₀ → SectionModelSurjections i u j jZ d (fun n ↦ (pull (Λ n) a₀).obj (M n)) := by
  subst h
  apply exists_closedParameter_sectionModelSurjections (adj := adj) (shV := shV) (shT := shT)
    B S x₀ ρ hρ a o k v ranges π₀ total (jT ≫ τ) J (oneRowGenericPoint Ω d) (genericPoint (Spec (.of T)))
    (oneRowGenericPoint_mem Ω d) (oneRowGenericPoint_liesOver Ω d) d
  intro n hn
  let M₀ := LAdicSheaf.etaleLevel B S 2 (F) 0
  let coeff := eqToIso (congrArg (fun w => (pull (Λ 0) w).obj M₀) spatial) ≪≫
    (etaleModuleInverseImageCompIso (Λ 0) χ α).app M₀
  exact oneRow_genericBinaryComplement_zero_of_pivots Ω d j jT χ sp o z opn J
    ((pull (Λ 0) α).obj M₀) ((pull (Λ 0) a).obj M₀) coeff pivots _ (by omega)

end DimensionGrowth.BettiPhaseGraph.GenericFlag
