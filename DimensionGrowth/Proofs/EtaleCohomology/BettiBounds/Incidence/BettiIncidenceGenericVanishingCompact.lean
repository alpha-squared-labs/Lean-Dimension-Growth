/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceGenericVanishingBoundary
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFiniteSpecializationCharts

/-! High compact group vanishing on the geometric generic hyperplane in
any model of the parameter fibre with any geometric compactification. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology

namespace DimensionGrowth.BettiPhaseGraph.GenericFlag

open BettiIncidenceBaseChange
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

local notation "S₀" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)
local notation "W" u:arg => (incidenceComplement (projectiveIncidence u)).toScheme

/-- On a separably closed field the compact module group vanishes if the
compact direct image has vanishing cohomology sheaf in that degree. -/
theorem compactGroup_zero_of_compactHomology {K : Type} [Field K] [IsSepClosed K] {X : Scheme}
    (v : X ⟶ Spec (.of K)) (J : CompactificationOf (Over.mk v)) (Λ : Type) [CommRing Λ]
    (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ X)) (q : ℤ)
    (hz : IsZero ((DerivedCategory.Plus.homologyFunctor _ q).obj ((derivedLowerShriek.{0,0} v J Λ).obj M))) :
    IsZero ((compactlySupportedCohomologyGroup.{0,0} K v J Λ q).obj M) := by
  have : HasLimitsOfSize.{0,0} (ModuleCat.{1} Λ) := ModuleCat.hasLimitsOfSize.{0,0,1}
  have : HasSheafify (Spec (.of K)).smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafifyEtale (Spec (.of K)) Λ
  have := isEquivalence_globalSections_of_isSepClosed K (ModuleCat.{1} Λ)
  let G := etaleModuleGlobalSections.{0,0} Λ (Spec (.of K))
  let C := (derivedLowerShriek.{0,0} v J Λ).obj M
  exact (G.map_isZero hz).of_iso ((Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso G q).app C)

variable {D X V P A U S : Scheme} [IsAffine D] [IsIntegral D]
    (K : Type) [Field K] [IsAlgClosed K] [NeZero (2:K)] [Algebra D.functionField K] [Algebra.IsAlgebraic D.functionField K]
    (f : X ⟶ D) [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f]
    (J : CompactificationOf (Over.mk f)) (b : V ⟶ X) [QuasiCompact b] [QuasiSeparated b]
    (j : U ⟶ S) [IsOpenImmersion j] (p : P ⟶ S) (c : A ⟶ P) [QuasiCompact c] [QuasiSeparated c] (τ : P ⟶ D)

local notation "g" => genericParameterMap D K
local notation "M" a:arg T:arg => EtaleModules.{0,0} (ZMod (2^a)) T

/-- The ordinary base changes and spatial boundary on the geometric
generic fibre follow from its cartesian diagrams and universal spatial
boundary. The conclusion is the original group tested by specialization. -/
theorem compactFibreGroup_zero_of_genericSpatialChart
    {X' V' : Scheme} (sX : X' ⟶ X) (f' : X' ⟶ Spec (.of K))
    [LocallyOfFiniteType f'] [QuasiCompact f'] [IsSeparated f'] (sqX : IsPullback sX f' f (g))
    (J' : CompactificationOf (Over.mk f')) (b' : V' ⟶ X') (e : V' ⟶ V) (sqV : IsPullback b' e sX b)
    {n : ℕ} (u : Fin n → K) {d : J'.space ⟶ P} {d₀ : J'.space ⟶ Spec (.of K)}
    (base : IsPullback d d₀ τ (g)) (h : W u ⟶ J'.space) (v : W u ⟶ A) (hyper : IsPullback h v d c)
    (s : V' ⟶ W u) [IsOpenImmersion s] (corner : IsPullback b' s J'.immersion h)
    (χ : X' ⟶ U) (sp : IsPullback χ J'.immersion j (d ≫ p)) (x : V ⟶ U) (xy : e ≫ x = b' ≫ χ)
    (a : ℕ) (L : M a V) (F : Sheaf U.smallEtaleTopology Ab.{1})
    (coef : (etaleModuleForgetAb.{0,0} (ZMod (2^a)) V).obj L ≅ (smallEtalePullbackAb x).obj F)
    (univ : ∀ {Z : Scheme} (l : Z ⟶ P) (q : ℕ), let E := (extensionByZero.{0,0} j).obj F
      IsZero ((smallEtalePullbackAb (l ≫ p)).obj E) →
      IsZero ((smallEtalePullbackAb l).obj (((smallEtalePushforwardAb c).rightDerived q).obj
        ((smallEtalePullbackAb (c ≫ p)).obj E))))
    (m : ℕ) (high : n < m) :
    IsZero (compactFibreGroup (ZMod (2^a)) f J (actualGenericParameterPoint D K).hom
      ((etaleModuleDerivedDirectImage.{0,0} (ZMod (2^a)) b).obj ((S₀).obj L)) (m:ℤ)) := by
  let Λ := ZMod (2^a)
  let i := (reducedSpatialBoundary J'.immersion).subschemeι
  let F' := (etaleModuleInverseImage.{0,0} Λ e).obj L
  let N := (etaleModuleDerivedDirectImage.{0,0} Λ b).obj ((S₀).obj L)
  have bce := fun q => algebraicGenericExchange_onCartesian b f K sqX sqV ((etaleModuleForgetAb.{0,0} Λ V).obj L) q
  let E := reverseSpatialExtensionExchangeIso i J'.immersion (reducedSpatialBoundary_ranges J'.immersion) h b' s corner
    ((etaleModuleForgetAb.{0,0} Λ V').obj F') (fun q => spatialFiberModule_higherBoundaryZero j p c τ K base hyper
      corner sp i (reducedSpatialBoundary_ranges J'.immersion) x xy Λ L F coef q (univ _ q))
  have z := affineExcision_of_reverseExchange f' J' b' h s a n (incidenceComplement_binaryVanishing u a) F' E m high
  have z' := compactGroup_zero_of_compactHomology f' J' Λ _ _ z
  let χ₀ := affineExcision_pullbackDirectImage b b' sX e sqV.w Λ L bce
  let α := compactFibreComplexOnChartIso f J (g) sX f' sqX J' Λ N (m:ℤ)
  exact z'.of_iso (α ≪≫ (compactlySupportedCohomologyGroup.{0,0} K f' J' Λ (m:ℤ)).mapIso χ₀)

end DimensionGrowth.BettiPhaseGraph.GenericFlag
