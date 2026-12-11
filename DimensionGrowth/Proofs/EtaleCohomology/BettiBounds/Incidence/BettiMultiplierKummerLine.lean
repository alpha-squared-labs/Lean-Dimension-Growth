/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteLisseLevels
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSmallLisseLevels
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LocallyFreeTensor

/-! The actual dyadic sign line is an admissible locally free base
coefficient for the finite-ring multiplier calculation. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology MonoidalCategory
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] Deligne.smallEtaleModuleLift_preservesSheafification Sheaf.monoidalCategory

variable (R : Type) [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "N" => ModuleCat.{1} R
local notation "up" => ModuleCat.uliftFunctor.{1,0} R
local notation "J" X:arg => Scheme.smallEtaleTopology X
local notation "liftMod" X:arg => sheafCompose (J X) (up)
local instance : HasLimitsOfSize.{0,0} (N) := hasLimitsOfSizeOfUnivLE _
local instance {X : Scheme.{0}} (V : X.Etale) : HasWeakSheafify ((J X).over V) (N) :=
  letI := Stacks.ConstantSheaf.hasSheafify_over_moduleCat.{1,0,0,1} (J X) R V
  inferInstance

/-- A small étale module line gives a locally free finite-rank coefficient
in the module universe of the projection formula. -/
theorem liftedLine_locallyFree {X : Scheme.{0}} (F : Sheaf (J X) (M))
    (line : F.IsLocallyConstantIn (J X) (fun E ↦ Nonempty (E ≅ ModuleCat.of R R))) :
    IsLocallyFreeEtaleModule R ((liftMod X).obj F) := by
  let P := fun E : ModuleCat.{0} R ↦ Nonempty (E ≅ ModuleCat.of R R)
  intro U
  obtain ⟨I,V,f,hV⟩ := (F.locallyConstantSieve P U).exists_eq_ofArrows
  refine ⟨I,V,f,hV ▸ (F.isLocallyConstantIn_iff P).mp line U,fun i ↦ ?_⟩
  have mem : F.locallyConstantSieve P U (f i) := hV ▸ Sieve.le_generate _ _ _ (Presieve.ofArrows.mk i)
  obtain ⟨E,⟨b⟩,⟨e⟩⟩ := (F.locallyConstantSieve_apply P (f i)).mp mem
  let q := (ULift.moduleEquiv : ULift.{1} E ≃ₗ[R] E).trans b.toLinearEquiv
  refine ⟨(up).obj E,⟨Module.Free.of_equiv q.symm,Module.Finite.equiv q.symm⟩,⟨?_⟩⟩
  let restriction := (J X).overPullback (N) (V i)
  let lift := (Functor.whiskeringRight (Over (V i))ᵒᵖ (M) (N)).obj (up)
  let c := ((Over.forget (V i)).pushforwardContinuousSheafificationCompatibility (N)
    ((J X).over (V i)) (J X)).app ((Functor.const X.Etaleᵒᵖ).obj ((up).obj E))
  exact c ≪≫ restriction.mapIso ((constantCommuteCompose (J X) (up)).app E).symm ≪≫
    ObjectProperty.isoMk _ (lift.mapIso ((sheafToPresheaf ((J X).over (V i)) (M)).mapIso e.symm))

/-- The square-root cover trivializes the original sign lattice before
any change of coefficients. This also works for dyadic quotient rings. -/
theorem liftedKummerSign_locallyFree (K : Type) [Field K] [IsAlgClosed K] (two : IsUnit (2 : K))
    {A : Type} [CommRing A] [Nontrivial A] [Algebra K A] (u : A) (hu : IsUnit u)
    (et : Algebra.Etale A (KummerSign.Cover u)) :
    IsLocallyFreeEtaleModule R ((liftMod (Spec (.of A))).obj (KummerSign.signSheaf u et R)) := by
  apply liftedLine_locallyFree
  let V := KummerSign.siteObject u et
  have twoA : IsUnit (2 : A) := by simpa only [map_ofNat] using two.map (algebraMap K A)
  let b := (KummerSign.cover_finiteEtale u hu twoA).2.some
  let : Module.Finite A (KummerSign.Cover u) := Module.Finite.of_basis b
  have : Surjective V.hom := ⟨Algebra.IsIntegral.comap_surjective A (KummerSign.Cover u)⟩
  apply locallyConstant_of_etaleCover V.hom
  let e := KummerSign.signSheaf_onCover K two u et R hu ≪≫ Sheaf.tensorUnitIsoConstantSheaf (J V.left) (M)
  exact (Sheaf.isLocallyConstantIn_constantSheaf (P := fun E : M ↦ Nonempty (E ≅ ModuleCat.of R R))
    ⟨Iso.refl _⟩).of_iso e.symm

end DimensionGrowth.BettiPhaseGraph
