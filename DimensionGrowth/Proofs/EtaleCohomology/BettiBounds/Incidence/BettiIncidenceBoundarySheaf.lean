/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceTensorAbelian
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleCoefficientsAbelianPullback

/-! Passage from a spatial sheaf annihilated by n to its finite-coefficient
model commutes with derived restriction and with the ordinary direct image
of its restriction to a transverse open. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.EtaleCohomology.EtaleCoefficients
namespace DimensionGrowth.BettiIncidenceBaseChange
attribute [local instance] HasDerivedCategory.standard hasLeftDerivedFunctor_ringedToposHom
  preservesFiniteColimits_pullbackTopos preservesFiniteLimits_pullbackTopos
  pullbackTopos_uliftZMod_additive etaleToSheaf_zmod_full etaleToSheaf_additive
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ)
local notation "Λ" => ULift.{1} (ZMod n)
local notation "Mod" S:arg => SheafOfModules.{1} (ProjectionFormulaConstant.etaleRing Λ S)
local notation "single" => DerivedCategory.singleFunctor _ 0
local notation "sing" => DerivedCategory.Plus.singleFunctor _ 0

private def pullbackSingle {V S : Scheme.{0}} (s : V ⟶ S) (M : Mod S) :
    (EtaleCoefficients.pullback Λ s).obj ((single).obj M) ≅
      (single).obj ((ringedToposHom Λ s).pullbackTopos.obj M) :=
  (Stacks.Sheaves.DerivedPullback.derivedPullbackIsoMapDerived (ringedToposHom Λ s)).app _ ≪≫
    ((ringedToposHom Λ s).pullbackTopos.mapDerivedCategorySingleFunctor 0).app M

/-- A calculation on all degree-zero finite-coefficient modules suffices for
every abelian torsion sheaf on the spatial factor, including extension by zero
of a local system from an open subset. -/
theorem spatialSheaf_boundaryZero {S X Y D : Scheme.{0}} (p : X ⟶ S) (h : Y ⟶ X) (i : D ⟶ X)
    (calcBoundary : ∀ M : Mod S,
      IsZero ((EtaleCoefficients.pullback Λ (i ≫ p)).obj ((single).obj M)) →
      IsZero ((EtaleCoefficients.pullback Λ i).obj ((pushforward Λ h).obj
        ((EtaleCoefficients.pullback Λ (h ≫ p)).obj ((single).obj M)))))
    (G : Sheaf S.smallEtaleTopology Ab.{1}) (ann : n • 𝟙 G = 0)
    (boundary : IsZero ((smallEtalePullbackAb (i ≫ p)).obj G)) :
    IsZero ((smallEtalePullbackAb i).rightDerivedFunctorPlus.obj
      ((smallEtalePushforwardAb h).rightDerivedFunctorPlus.obj
        ((sing).obj ((smallEtalePullbackAb (h ≫ p)).obj G)))) := by
  obtain ⟨M, ⟨μ⟩⟩ := (mem_essImage_etaleToSheaf_iff n S G).2 ann
  let u {V : Scheme.{0}} (s : V ⟶ S) :=
    (pullbackEtaleToSheafIso n s).app M ≪≫ (smallEtalePullbackAb s).mapIso μ
  let P := (ringedToposHom Λ (i ≫ p)).pullbackTopos.obj M
  have hp : IsZero P := IsZero.of_full_of_faithful_of_isZero (etaleToSheaf Λ D) _
    (boundary.of_iso (u (i ≫ p)))
  have hm := calcBoundary M (((single).map_isZero hp).of_iso (pullbackSingle n (i ≫ p) M))
  let N := (ringedToposHom Λ (h ≫ p)).pullbackTopos.obj M
  let K := (sing).obj N
  let β := pullbackSingle n (h ≫ p) M ≪≫ ((DerivedCategory.Plus.singleFunctorιIso _ 0).app N).symm
  have hK := directImage_boundaryZero_abelian n h i K (hm.of_iso
    ((EtaleCoefficients.pullback Λ i).mapIso ((pushforward Λ h).mapIso β)).symm)
  let δ : (forgetDerivedPlus Λ Y).obj K ≅ (sing).obj ((etaleToSheaf Λ Y).obj N) :=
    DerivedCategory.Plus.ι.preimageIso (((etaleToSheaf Λ Y).mapDerivedCategorySingleFunctor 0).app N)
  let γ := δ ≪≫ (sing).mapIso (u (h ≫ p))
  exact hK.of_iso ((smallEtalePullbackAb i).rightDerivedFunctorPlus.mapIso
    ((smallEtalePushforwardAb h).rightDerivedFunctorPlus.mapIso γ)).symm

end DimensionGrowth.BettiIncidenceBaseChange
