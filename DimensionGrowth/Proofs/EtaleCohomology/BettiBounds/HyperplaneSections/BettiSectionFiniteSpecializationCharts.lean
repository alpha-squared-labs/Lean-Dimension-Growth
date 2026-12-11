/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFiniteSpecializationPrecision
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ProperBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperFrobeniusLeray

/-! The geometric compact groups of arbitrary Cartesian models of a closed
parameter fibre, including independently prescribed geometric compactifications. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 600000

variable {A Y U : Scheme.{0}} {Ω : Type} [Field Ω]
  (h : A ⟶ Y) [LocallyOfFiniteType h] [QuasiCompact h] [IsSeparated h] (J : CompactificationOf (Over.mk h))
  (g : Spec (.of Ω) ⟶ Y) (s : U ⟶ A) (u : U ⟶ Spec (.of Ω))
  [LocallyOfFiniteType u] [QuasiCompact u] [IsSeparated u]
  (sq : IsPullback s u h g) (j : CompactificationOf (Over.mk u)) (R : Type) [CommRing R] [Finite R]
local notation "H" q:arg => DerivedCategory.Plus.homologyFunctor _ q
local notation "S₀" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)
local notation "pull" R:arg v:arg => etaleModuleInverseImage.{0,0} R v
local notation "C" u:arg j:arg R:arg q:arg => compactlySupportedCohomologyGroup.{0,0} Ω u j R q

/-- The compact group of a torsion complex at a parameter point is independent
of the model of the geometric fibre and its compactification. -/
def compactFibreComplexOnChartIso (K : DerivedCategory.Plus (EtaleModules.{0,0} R A)) (q : ℤ) :
    compactFibreGroup R h J g K q ≅
      (C u j R q).obj ((etaleModuleDerivedInverseImagePlus.{0,0} R s).obj K) := by
  let Ks := (etaleModuleDerivedInverseImagePlus.{0,0} R s).obj K
  let L := etaleModuleDerivedGlobalSections.{0,0} R (Spec (.of Ω)) ⋙ (H q)
  have tor := isTorsionPlus_of_finite R A K
  have := isIso_derivedLowerShriekBaseChange_app R sq J K tor
  exact (parameterCompactGroupIso R h J g K tor q).symm ≪≫
    L.mapIso (asIso ((derivedLowerShriekBaseChange.{0,0} R sq J).app K)) ≪≫ L.mapIso
      ((derivedLowerShriekCompactificationIso u (J.baseChange sq) j R).app ⟨Ks,isTorsionPlus_of_finite R U Ks⟩)

/-- A geometric model of the closed fibre computes its native group, with
any compactification of the model and every cohomological degree. -/
def nativeFibreGroupOnChartIso (F : EtaleModules.{0,0} R A) (q : ℤ) :
    nativeFibreGroup h J g R F q ≅ (C u j R q).obj ((S₀).obj ((pull R s).obj F)) := by
  let K := (S₀).obj F
  let es : (etaleModuleDerivedInverseImagePlus.{0,0} R s).obj K ≅ (S₀).obj ((pull R s).obj F) :=
    DerivedCategory.Plus.ι.preimageIso (((pull R s).mapDerivedCategorySingleFunctor 0).app F)
  exact (compactFibreSingleIso R h J g F q).symm ≪≫ compactFibreComplexOnChartIso h J g s u sq j R K q ≪≫
    (C u j R q).mapIso es

variable {V Z S : Scheme.{0}} (v : Z ⟶ A) [IsClosedImmersion v] (JZ : CompactificationOf (Over.mk (v ≫ h)))
  (sZ : V ⟶ Z) (i : V ⟶ U) [LocallyOfFiniteType (i ≫ u)] [QuasiCompact (i ≫ u)] [IsSeparated (i ≫ u)]
  (sqZ : IsPullback sZ (i ≫ u) (v ≫ h) g) (jZ : CompactificationOf (Over.mk (i ≫ u)))
  (comm : sZ ≫ v = i ≫ s) (a : A ⟶ S) (a₀ : U ⟶ S) (spatial : s ≫ a = a₀)
local notation "onA" M:arg => (pull R a).obj M
local notation "onU" M:arg => (pull R a₀).obj M

include sq sqZ comm spatial in
/-- Transport the native specialization surjection to the original spatial
sheaf on the prescribed ambient chart and its inverse image on the section. -/
theorem geometricGroups_of_nativeFibreSurjection (M : EtaleModules.{0,0} R S) (p q : ℤ)
    (levels : ∃ t : nativeFibreGroup (v ≫ h) JZ g R ((pull R v).obj (onA M)) q ⟶
        nativeFibreGroup h J g R (onA M) p, Function.Surjective t) :
    ∃ t : (C (i ≫ u) jZ R q).obj ((S₀).obj ((pull R i).obj (onU M))) ⟶
      (C u j R p).obj ((S₀).obj (onU M)), Function.Surjective t := by
  let e : (pull R s).obj (onA M) ≅ onU M :=
    ((etaleModuleInverseImageCompIso R s a).app M).symm ≪≫
      (eqToIso (congrArg (etaleModuleInverseImage.{0,0} R) spatial)).app M
  let eZ : (pull R sZ).obj ((pull R v).obj (onA M)) ≅ (pull R i).obj (onU M) :=
    ((etaleModuleInverseImageCompIso R sZ v).app (onA M)).symm ≪≫
      (eqToIso (congrArg (etaleModuleInverseImage.{0,0} R) comm)).app (onA M) ≪≫
        (etaleModuleInverseImageCompIso R i s).app (onA M) ≪≫ (pull R i).mapIso e
  let right := nativeFibreGroupOnChartIso h J g s u sq j R (onA M) p ≪≫ ((S₀) ⋙ (C u j R p)).mapIso e
  let left := nativeFibreGroupOnChartIso (v ≫ h) JZ g sZ (i ≫ u) sqZ jZ R ((pull R v).obj (onA M)) q ≪≫
    ((S₀) ⋙ (C (i ≫ u) jZ R q)).mapIso eZ
  obtain ⟨t,ht⟩ := levels
  exact ⟨left.inv ≫ t ≫ right.hom, right.toLinearEquiv.surjective.comp (ht.comp left.toLinearEquiv.symm.surjective)⟩

end DimensionGrowth.BettiPhaseGraph.GenericFlag
