/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierLisseOpenCritical
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveSchemePermutation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocallyConstantPullback.SmallEtaleStability
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.CoefficientHypotheses
public import StacksFrontier.CategoryTheory.Sites.LocallyConstant.DenseSubsite
public import StacksFrontier.CategoryTheory.Sites.LocallyConstant.FiniteRingModuleUnderlyingAbelian

/-! Constructible modules on the polynomial line become finite locally
constant abelian sheaves on a nonzero principal open, on the full small étale site. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections Stacks.ConstantSheaf
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "Ab₁" => AddCommGrpCat.{1}
local instance (Λ : Type 1) [CommRing Λ] : HasLimitsOfSize.{0,0} (ModuleCat.{1} Λ) :=
  hasLimitsOfSizeOfUnivLE _

/-- Forgetting finite-ring scalars on a bounded site and transporting to the full
small étale site preserves finite local constancy. -/
theorem fourierFiniteLocallyConstant_ab_of_bounded {B : BigEtaleSite.{0}} (U : B.Scheme)
    (Λ : Type 1) [CommRing Λ] [Finite Λ]
    (N : Sheaf (SmallEtale.topology B U.obj U.property) (ModuleCat.{1} Λ))
    (lc : IsFiniteTypeLocallyConstant Λ (SmallEtale.topology B U.obj U.property) N) :
    IsFiniteLocallyConstant U.obj.smallEtaleTopology
      ((sheafCompose U.obj.smallEtaleTopology (forget₂ (ModuleCat.{1} Λ) Ab₁)).obj
        ((SmallEtale.sheafEquiv B U.obj U.property (ModuleCat.{1} Λ)).functor.obj N)) := by
  let J := SmallEtale.topology B U.obj U.property
  let V := SmallEtale.sheafEquiv B U.obj U.property (ModuleCat.{1} Λ)
  have h : IsFiniteLocallyConstant J N := by
    constructor
    intro W
    obtain ⟨I,T,f,cov,triv⟩ := lc W
    refine ⟨I,T,f,cov,fun i ↦ ?_⟩
    obtain ⟨M,fg,e⟩ := triv i
    have : Module.Finite Λ M := (ModuleCat.isFG_iff _).mp fg
    exact ⟨M, Module.finite_of_finite Λ, e⟩
  let A := sheafCompose J (forget₂ (ModuleCat.{1} Λ) Ab₁)
  have hc := isFiniteLocallyConstant_forget₂Module J Λ N h
  apply (SmallEtale.isFiniteLocallyConstant_abelian_iff_toEtaleSite B U.obj U.property _).mpr
  exact isFiniteLocallyConstant_congr J (A.mapIso (V.unitIso.app N)) (hF := hc)

section
variable (R : Type) [CommRing R] [IsDomain R]
local notation "affine" => Spec (.of R)
local notation "B" => BigEtaleSite.containing (affine)
local notation "S" => (B).obj (affine) (BigEtaleSite.contains_containing (affine))
local notation "Λ" => ULift.{1} (ZMod 2)
local notation "A" => ModuleCat.{1} (Λ)
local notation "J" U:arg => SmallEtale.topology (B) (U).obj (U).property
local notation "φ" => sheafCompose (affine).smallEtaleTopology (forget₂ (A) Ab₁)
local notation "Vₘ" => SmallEtale.sheafEquiv (B) (affine) (BigEtaleSite.contains_containing (affine)) (A)

/-- A single nonempty principal open suffices for each constructible module,
with finite local constancy in the original large coefficient category. -/
theorem fourierAffine_constructiblePrincipalLisse (M : Sheaf (J S) (A))
    (hc : IsConstructibleModuleSheaf (B) (S) (Λ) M) :
    ∃ D : R, D ≠ 0 ∧ IsFiniteLocallyConstant (Spec (.of (Localization.Away D))).smallEtaleTopology
      ((Stacks.EtaleCohomology.etaleRestriction.{0,0} (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away D))))).obj
        ((φ).obj ((Vₘ).functor.obj M))) := by
  classical
  obtain ⟨strata,lisse⟩ := hc ⟨⊤, isAffineOpen_top (affine)⟩
  let η := genericPoint (affine)
  obtain ⟨i,pt⟩ := Set.mem_iUnion.mp (show η ∈ ⋃ i, Set.range ((B).inclusion.map (strata.inclusion i)).base
    from strata.covers ▸ trivial)
  let U := strata.piece i
  let j := strata.inclusion i
  have : IsImmersion ((B).inclusion.map j) := strata.isImmersion i
  have : IsOpenImmersion ((B).inclusion.map j) := fourierGenericStratum_isOpenImmersion (X := (affine)) ((B).inclusion.map j) pt
  have hopen : IsOpen (Set.range ((B).inclusion.map j).base) := ((B).inclusion.map j).isOpenEmbedding.isOpen_range
  obtain ⟨_, ⟨D,rfl⟩, mem, inside⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hopen η pt
  have nz : D ≠ 0 := by rintro rfl; exact mem η.asIdeal.zero_mem
  let p := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away D)))
  have range : Set.range p.base = (PrimeSpectrum.basicOpen D : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away D) D
  let g := IsOpenImmersion.lift ((B).inclusion.map j) p (range ▸ inside)
  have fac := IsOpenImmersion.lift_fac ((B).inclusion.map j) p (range ▸ inside)
  have contains : (B).Contains (Spec (.of (Localization.Away D))) := Scheme.size_lt_of_mono_of_isStrongPrelimit (B).cutoff_isStrongPrelimit p (S).property
  let T := (B).obj (Spec (.of (Localization.Away D))) contains
  let gB : T ⟶ U := ObjectProperty.homMk g
  let pB : T ⟶ (S) := ObjectProperty.homMk p
  have eq : gB ≫ j = pB := by ext1; exact fac
  have := SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat.{0,1,0} (B) (Λ)
  have := SmallEtale.hasWeakSheafify_over_moduleCat.{0,1,0} (B) (Λ)
  have : (smallEtaleBaseChange (B) pB).IsContinuous (J S) (J T) := smallEtaleBaseChange_isContinuous (B) pB
  let pull := (smallEtaleBaseChange (B) pB).sheafPullback (A) (J S) (J T)
  have h := isFiniteTypeLocallyConstant_smallEtaleSheafPullback (B) (Λ) gB _ (lisse i)
  have c := (smallEtaleSheafPullbackCompIso (B) T U (S) gB j (A)).app M
  rw [eq] at c
  have ht := isFiniteTypeLocallyConstant_congr (J T) (Λ) c h
  have : Etale ((B).inclusion.map pB) := inferInstanceAs (Etale p)
  let forget := sheafCompose T.obj.smallEtaleTopology (forget₂ (A) Ab₁)
  let e := forget.mapIso (fourierEtale_restrictModuleIso (B) pB (Λ) M)
  exact ⟨D,nz,isFiniteLocallyConstant_congr _ e.symm (hF :=
    fourierFiniteLocallyConstant_ab_of_bounded T (Λ) (pull.obj M) ht)⟩
end

variable (K : Type) [Field K]
local notation "line" => Spec (.of (Polynomial K))
local notation "B" => BigEtaleSite.containing (line)
local notation "S" => (B).obj (line) (BigEtaleSite.contains_containing (line))
local notation "Λ" => ULift.{1} (ZMod 2)
local notation "A" => ModuleCat.{1} (Λ)
local notation "J" U:arg => SmallEtale.topology (B) (U).obj (U).property
local notation "φ" => sheafCompose (line).smallEtaleTopology (forget₂ (A) Ab₁)
local notation "Vₘ" => SmallEtale.sheafEquiv (B) (line) (BigEtaleSite.contains_containing (line)) (A)

/-- A single nonempty polynomial open suffices for each constructible module,
with finite local constancy in the original large coefficient category. -/
theorem fourierAffineLine_constructiblePrincipalLisse (M : Sheaf (J S) (A))
    (hc : IsConstructibleModuleSheaf (B) (S) (Λ) M) :
    ∃ D : Polynomial K, D ≠ 0 ∧ IsFiniteLocallyConstant (parameterOpen D).smallEtaleTopology
      ((Stacks.EtaleCohomology.etaleRestriction.{0,0} (parameterInclusion D)).obj
        ((φ).obj ((Vₘ).functor.obj M))) :=
  fourierAffine_constructiblePrincipalLisse (Polynomial K) M hc

end DimensionGrowth
