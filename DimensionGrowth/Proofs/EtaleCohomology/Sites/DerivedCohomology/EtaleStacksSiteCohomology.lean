/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleDenseSubsite
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.DenseSubsiteGlobalCohomology
public import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianUnivLE
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactCoefficientTower
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientUniverseFunctor

/-! Comparison with the bounded small étale site used in Stacks 03V2 and 03VH.
The comparison is natural in the abelian sheaf and applies to the project’s
extension by zero and inverse systems of finite-level compact groups. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EtaleSiteComparison
set_option quotPrecheck false
variable (B : BigEtaleSite.{0}) (S : Scheme.{0}) (h : B.Contains S)
local notation "G" => SmallEtale.toEtaleSite B S h
local notation "J" => SmallEtale.topology B S h
local notation "K" => Scheme.smallEtaleTopology S
local notation "Ab" => AddCommGrpCat.{1}

universe v

/-- Restriction to the bounded site is inverse to this equivalence of module sheaves. -/
def boundedSiteModuleSheaves (R : Type) [Ring R] :
    Sheaf (J) (ModuleCat.{v} R) ≌ Sheaf (K) (ModuleCat.{v} R) := by
  letI : HasLimitsOfSize.{0,0} (ModuleCat.{v} R) := hasLimitsOfSizeOfUnivLE _
  exact SmallEtale.sheafEquiv B S h (ModuleCat.{v} R)

section Instances
variable {C : Type 1} [Category.{0} C] (T : GrothendieckTopology C)
private theorem abSheafify : HasSheafify T Ab :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} T
attribute [local instance] abSheafify
private theorem abLocallySmall : LocallySmall.{1} (Sheaf T Ab) :=
  Sheaf.locallySmall_of_small.{1,1,0,1,2} T Ab
private theorem abEnoughInjectives : EnoughInjectives (Sheaf T Ab) :=
  Sheaf.enoughInjectives_of_small.{1,1,0,1,2} T Ab
attribute [local instance] abLocallySmall abEnoughInjectives
private theorem abHasExt : HasExt.{1} (Sheaf T Ab) :=
  hasExt_of_enoughInjectives.{1} _
end Instances

local instance : HasSheafify (J) Ab := abSheafify (J)
local instance : HasSheafify (K) Ab := abSheafify (K)
local instance : EnoughInjectives (Sheaf (J) Ab) := abEnoughInjectives (J)
local instance : EnoughInjectives (Sheaf (K) Ab) := abEnoughInjectives (K)
local instance : HasExt.{1} (Sheaf (J) Ab) := abHasExt (J)
local instance : HasExt.{1} (Sheaf (K) Ab) := abHasExt (K)

/-- In every degree, restriction identifies the ordinary étale cohomology
of an abelian sheaf on the common site with its cohomology on the bounded site. -/
def boundedSiteCohomology (n : ℕ) :
    (G).sheafPushforwardContinuous Ab (J) (K) ⋙ Sheaf.functorH.{1,1,0,1} (J) n ≅
      Sheaf.functorH.{1,1,0,1} (K) n := by
  letI (X : S.Etaleᵒᵖ) : HasLimitsOfShape (StructuredArrow X (G).op) Ab :=
    hasLimitsOfShape_of_essentiallySmall.{0} _ _
  exact Stacks.Cohomology.DenseSubsiteGlobal.sheafCohomologyIsoOfIsEquivalence.{1,0,1} (J) (K) (G) n

open Stacks.Cohomology.CoefficientLift
/-- Raising the coefficient universe preserves sheafification and injectives on the common site. -/
theorem smallEtaleCoefficientLiftProperties :
    (K).PreservesSheafification AddCommGrpCat.uliftFunctor.{1,0} ∧
    (sheafCompose (K) AddCommGrpCat.uliftFunctor.{1,0}).PreservesInjectiveObjects := by
  let Jₐ := Scheme.AffineEtale.topology S
  let e := equivSmallModel.{0} S.AffineEtale
  let J₀ := e.inverse.inducedTopology Jₐ
  let a := Scheme.AffineEtale.Spec S
  have : HasSheafify Jₐ Ab := abSheafify Jₐ
  have : HasLimitsOfSize.{0,0} Ab := hasLimitsOfSizeOfUnivLE _
  have : (a.sheafPushforwardContinuous Ab Jₐ (K)).IsEquivalence :=
    Functor.isEquivalence_of_isOneHypercoverDense _ _ _ _
  have : (e.inverse.sheafPushforwardContinuous AddCommGrpCat.{0} J₀ Jₐ).IsEquivalence :=
    (e.sheafCongr Jₐ J₀ AddCommGrpCat.{0}).isEquivalence_functor
  have : (e.inverse.sheafPushforwardContinuous Ab J₀ Jₐ).IsEquivalence :=
    (e.sheafCongr Jₐ J₀ Ab).isEquivalence_functor
  obtain ⟨_, _⟩ := sheafUlift_properties_of_small_subsite.{0,1} J₀ Jₐ e.inverse
  exact ⟨GrothendieckTopology.PreservesSheafification.transport (K) Jₐ a _ _,
    sheafCompose_preservesInjectives_of_restriction Jₐ (K) a _⟩

local notation "L" => sheafCompose (K) AddCommGrpCat.uliftFunctor.{1,0}
local notation "res" => (G).sheafPushforwardContinuous Ab (J) (K)

local instance : (K).PreservesSheafification AddCommGrpCat.uliftFunctor.{1,0} :=
  (smallEtaleCoefficientLiftProperties S).1
local instance : (L).PreservesInjectiveObjects := (smallEtaleCoefficientLiftProperties S).2

/-- The cohomology comparison across the site and coefficient universes commutes
with all morphisms of abelian sheaves, including coefficient transitions. -/
def boundedSiteCohomologyComparison (n : ℕ) :
    Sheaf.functorH.{0,0,0,1} (K) n ⋙ AddCommGrpCat.uliftFunctor.{1,0} ≅
      (L) ⋙ (res) ⋙ Sheaf.functorH.{1,1,0,1} (J) n :=
  coefficientLiftCohomologyIso.{0,1} (K) n ≪≫
    Functor.isoWhiskerLeft (L) (boundedSiteCohomology B S h n).symm

/-- Additive equivalence on the actual abelian groups, without an outer universe lift. -/
def boundedSiteLiftedCohomology (F : Sheaf (K) AddCommGrpCat.{0}) (n : ℕ) :
    Sheaf.H.{0} F n ≃+ Sheaf.H.{1} ((res).obj ((L).obj F)) n :=
  AddEquiv.ulift.symm.trans (((boundedSiteCohomologyComparison B S h n).app F).addCommGroupIsoToAddEquiv)

/-- For any chosen compactification the comparison applies to the project's
extension by zero, with the actual compact groups on the left. -/
def boundedSiteCompactCohomology {X : Scheme.{0}} (j : X ⟶ S) [IsOpenImmersion j]
    {R : Type} [Ring R] (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (n : ℕ) :
    EtaleCompactSections.compactCohomology j F n ≃+
      Sheaf.H.{1} ((res).obj ((L).obj (EtaleCompactSections.compactAbelianSheaf j F))) n :=
  boundedSiteLiftedCohomology B S h (EtaleCompactSections.compactAbelianSheaf j F) n

/-- Integral inverse limits of cohomology towers agree under the same site and
coefficient-universe comparison, with the given transition maps. -/
def boundedSiteCohomologyLimit (D : ℕᵒᵖ ⥤ Sheaf (K) AddCommGrpCat.{0}) (n : ℕ) :
    AddCommGrpCat.uliftFunctor.{1,0}.obj (limit (D ⋙ Sheaf.functorH.{0,0,0,1} (K) n)) ≅
      limit (D ⋙ (L) ⋙ (res) ⋙ Sheaf.functorH.{1,1,0,1} (J) n) :=
  preservesLimitIso _ _ ≪≫ lim.mapIso ((Functor.associator _ _ _) ≪≫
    Functor.isoWhiskerLeft D (boundedSiteCohomologyComparison B S h n))

open FixedSquareEllipticOpen in
/-- The inverse limit of the project's compact cohomology of the parameter
curve has the same value on the bounded site, using its original character
sheaves and the reductions of their group-ring coefficients. -/
def boundedSiteCharacterTower (k : Type) [Field k] [Fintype k]
    {K' : Type} [Field K'] [Algebra k K'] [NeZero (2 : K')] [NeZero (3 : K')]
    (m d e : K') (C : TauCeti.Compactification (EtaleCompactSections.parameterStructure (fixedSquareDiscriminant m d e)))
    (hC : B.Contains C.Xbar) (i : ℕ) :
    AddCommGrpCat.uliftFunctor.{1,0}.obj (limit (characterCompactTower k m d e C i)) ≅
      limit (characterCompactSheafTower k m d e C ⋙
        sheafCompose C.Xbar.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0} ⋙
        (SmallEtale.toEtaleSite B C.Xbar hC).sheafPushforwardContinuous Ab
          (SmallEtale.topology B C.Xbar hC) C.Xbar.smallEtaleTopology ⋙
        Sheaf.functorH.{1,1,0,1} (SmallEtale.topology B C.Xbar hC) i) :=
  boundedSiteCohomologyLimit B C.Xbar hC (characterCompactSheafTower k m d e C) i

end DimensionGrowth.EtaleSiteComparison
