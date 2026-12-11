/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseRelativeKunneth
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.CompactSupportGeometricVanishing

/-! Detection of individual arithmetic compact direct images over a finite
field by geometric compact cohomology in the same degree. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.PhasePair
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (Λ : Type) [CommRing Λ] [Finite Λ] {k : Type} [Field k] {X : Scheme.{0}}
  (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (K : Type) [Field K] [Algebra k K] [IsSepClosed K]
  (G : EtaleModules.{0,0} Λ X) (i : ℤ)
local notation "g" => specAlgebraMap k K
local notation "Γ" => etaleModuleGlobalSections.{0,0} Λ (Spec (.of K))

/-- The fibre module of the i-th arithmetic direct image is Hⁱ_c over the
chosen separably closed field, degree by degree. -/
def arithmeticCompactFibreIso :
    (Γ).obj ((etaleModuleInverseImage.{0,0} Λ (g)).obj (relativeCompactCohomology Λ f j G i)) ≅
      (compactSupportSheafCohomology Λ f j K i).obj G := by
  have : HasLimitsOfSize.{0,0} (ModuleCat.{1} Λ) := ModuleCat.hasLimitsOfSize.{0,0,1}
  have := isEquivalence_globalSections_of_isSepClosed K (ModuleCat.{1} Λ)
  let C := (DerivedCategory.Plus.singleFunctor _ 0).obj G
  let D := (derivedLowerShriek.{0,0} f j Λ).obj C
  let sq := IsPullback.of_hasPullback f (g)
  let change := compactlySupportedCohomologyGroupBaseChangeIso Λ sq j C (isTorsionPlus_of_finite Λ X C) i
  let single := (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle
    (etaleModuleInverseImage.{0,0} Λ (pullback.fst f (g))) 0).app G
  exact (Γ).mapIso (etaleModuleInverseImageHomologyIso Λ (g) D i) ≪≫
    ((Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso (Γ) i).app _).symm ≪≫ change ≪≫
    (compactlySupportedCohomologyGroup.{0,0} K (pullback.snd f (g)) (j.baseChange sq) Λ i).mapIso single ≪≫
    (compactSupportSheafCohomologyIsoCompactlySupportedCohomologyGroup Λ f j K G i).symm

/-- A single vanishing geometric cohomology group kills the corresponding
cohomology sheaf on the arithmetic point. -/
theorem arithmeticCompactZero_of_geometric
    (h : Subsingleton ((compactSupportSheafCohomology Λ f j K i).obj G)) :
    IsZero (relativeCompactCohomology Λ f j G i) := by
  have : HasLimitsOfSize.{0,0} (ModuleCat.{1} Λ) := ModuleCat.hasLimitsOfSize.{0,0,1}
  have := isEquivalence_globalSections_of_isSepClosed K (ModuleCat.{1} Λ)
  have hz := (ModuleCat.isZero_of_subsingleton ((compactSupportSheafCohomology Λ f j K i).obj G)).of_iso
    (arithmeticCompactFibreIso Λ f j K G i)
  refine isZero_of_forall_isZero_etaleModuleInverseImage Λ (ι := PUnit) (fun _ ↦ (g))
    (iUnion_range_specAlgebraMap (k := k) K) _ fun _ ↦ ?_
  rw [IsZero.iff_id_eq_zero]
  exact (Γ).map_injective (((Γ).map_id _).trans ((hz.eq_of_src _ _).trans ((Γ).map_zero _ _).symm))

end DimensionGrowth.PhasePair
