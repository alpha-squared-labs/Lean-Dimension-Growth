/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricCompactTower
public import StacksFrontier.CategoryTheory.Abelian.ExtAdjunctionTwist
public import StacksFrontier.CategoryTheory.Sites.SheafPullbackMonoidalUnit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleFlatTensorExact
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleInverseImageMonoidal

/-! The Ext operator occurring in the Stacks derived Frobenius comparison,
written using its monoidal unit and the adjunction on module sheaves. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Frobenius Stacks.Cohomology.GlobalSections
namespace DimensionGrowth.EtaleSiteComparison
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] Sheaf.monoidalCategory etaleModuleInverseImageSheafPullbackMonoidal
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  isMonoidal_W_etaleModules
  ObjectProperty.IsConservativeFamilyOfPoints.moduleCat_preservesColimits_tensorLeft
  ObjectProperty.IsConservativeFamilyOfPoints.moduleCat_preservesColimits_tensorRight

variable (R : Type) [CommRing R]
local notation "M" => ModuleCat.{1} R
local instance adjunctionModuleColimits : HasColimitsOfSize.{1,1} (M) :=
  ModuleCat.hasColimitsOfSize.{1,0,1,1} R
local instance adjunctionModuleExt (S : Scheme.{0}) : HasExt.{1} (Sheaf S.smallEtaleTopology (M)) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} S.smallEtaleTopology (M)
  have := etaleModules_enoughInjectives.{0,0} R S
  exact hasExt_of_enoughInjectives.{1} _

/-- For an arbitrary module coefficient twist, Ext restriction followed
by its adjoint is the Stacks adjunction action on the twisted class. -/
theorem moduleExtRestriction_twist_eq_adjunction {T : Scheme.{0}} (g : T ⟶ T)
    (N : EtaleModules.{0,0} R T) (τ : N ⟶ (etaleModuleDirectImage R g).obj N) (n : ℕ)
    (z : Ext.{1} (constantModuleSheaf R T.smallEtaleTopology) N n) :
    (extFunctorObj (constantModuleSheaf R T.smallEtaleTopology) n).map
      (((etaleModuleInverseImageAdj R g).homEquiv _ _).symm τ) (etaleModuleExtRestriction R g N n z) =
    Stacks.ExtCup.adjunctionExtMap (etaleModuleInverseImage R g) (etaleModuleDirectImage R g)
      (etaleModuleInverseImageAdj R g) N (z.comp (Ext.mk₀ τ) (add_zero n)) := by
  refine Eq.trans ?_ (Stacks.ExtCup.twistAction_homEquiv_symm _ _ (etaleModuleInverseImageAdj R g) τ z)
  let : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{0}) :=
    (HasRingHomProperty.isMultiplicative RingHom.Etale.stableUnderComposition RingHom.Etale.containsIdentities :
      MorphismProperty.IsMultiplicative (@Etale : MorphismProperty Scheme.{0})).toContainsIdentities
  let V : T.Etale := MorphismProperty.Over.mk ⊤ (𝟙 T) (by infer_instance)
  let hV : IsTerminal V := MorphismProperty.Over.mkIdTerminal _ _
  have : ∀ V : T.Etaleᵒᵖ, IsFiltered (CostructuredArrow (smallEtaleBaseChange g).op V) :=
    fun V ↦ IsFiltered.of_equivalence (structuredArrowOpEquivalence (smallEtaleBaseChange g) V.unop)
  have : ∀ (V : T.Etaleᵒᵖ) (N : M), PreservesColimitsOfShape (CostructuredArrow (smallEtaleBaseChange g).op V)
      ((MonoidalCategory.curriedTensor (M)).flip.obj N) := fun _ N ↦ by
    have : PreservesColimitsOfSize.{0,1} (MonoidalCategory.tensorRight N) :=
      preservesColimitsOfSize_shrink.{1,1,0,1} _
    exact inferInstanceAs (PreservesColimitsOfShape _ (MonoidalCategory.tensorRight N))
  have : ∀ (V : T.Etaleᵒᵖ) (N : M), PreservesColimitsOfShape (CostructuredArrow (smallEtaleBaseChange g).op V)
      ((MonoidalCategory.curriedTensor (M)).obj N) := fun _ N ↦
    inferInstanceAs (PreservesColimitsOfShape _ (MonoidalCategory.tensorLeft N))
  have hunit : Functor.LaxMonoidal.ε (etaleModuleInverseImage R g) =
      (etaleModuleInverseImageConstantIso R g).inv.app (ModuleCat.of R (ULift.{1} R)) :=
    Functor.sheafPullbackMonoidal_ε (smallEtaleBaseChange g) (M) T.smallEtaleTopology T.smallEtaleTopology
      hV (hV.isTerminalObj (smallEtaleBaseChange g))
  rw [etaleModuleExtRestriction_apply, Stacks.ExtCup.twistAction, Stacks.ExtCup.mapUnit, hunit]
  rfl

variable {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j]
  {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
  (p l : ℕ) [Fact p.Prime] [CharP k p] [CharP Ω p] (hcard : Fintype.card k = p ^ l)
  (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ x, σ x = x ^ Fintype.card k) (fY : Y ⟶ Spec (.of k))
local notation "Yk" => Over.mk fY
local notation "πk" => fieldBaseChangeProj (Yk) Ω
local notation "sk" => IsPullback.of_hasPullback fY (specAlgebraMap k Ω)
local notation "Gk" => geometricFrobeniusBaseChange (Yk) Ω p l hcard
local notation "N₀" => sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R) ⋙
  etaleModuleExtensionByZero.{0,0} R j

include hσ in
/-- Under the original compact comparison Frobenius acts by the exact
Ext expression in the Stacks comparison with derived compact supports. -/
theorem geometricCompactModuleExt_stacksAdjunction
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (n : ℕ)
    (x : ((arithmeticPullback (πk) AddCommGrpCat.{0}).obj (compactAbelianSheaf j F)).H.{0} n) :
    geometricCompactModuleExt j R (πk) F n ((deckCohomology (πk) (baseChangedConstantIso (sk) σ.symm)
      (baseChangedConstantIso_projection (sk) σ.symm) n).app (compactAbelianSheaf j F) x) =
    Stacks.ExtCup.adjunctionExtMap (etaleModuleInverseImage R (Gk)) (etaleModuleDirectImage R (Gk))
      (etaleModuleInverseImageAdj R (Gk)) ((geometricCompactModule j R (πk)).obj F)
      ((geometricCompactModuleExt j R (πk) F n x).comp
        (Ext.mk₀ ((frobeniusBaseChangeTwist R (Yk) Ω p l hcard).app ((N₀).obj F))) (add_zero n)) :=
  (geometricCompactModuleExt_stacksFrobenius j R p l hcard σ hσ fY F n x).trans
    (moduleExtRestriction_twist_eq_adjunction R (Gk) _ _ n _)

end DimensionGrowth.EtaleSiteComparison
