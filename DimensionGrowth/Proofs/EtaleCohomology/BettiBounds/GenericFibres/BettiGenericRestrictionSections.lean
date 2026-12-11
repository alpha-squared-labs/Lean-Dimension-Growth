/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleGlobalSectionGerms
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitSectionsEvaluation
import all DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitSectionsEvaluation
import all DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitStalkSections
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleGlobalSectionsBaseChange
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleGlobalSectionsBaseChange
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDerivedSectionResolutions
import Mathlib.RingTheory.Flat.Basic

/-! Katz, *Sums of Betti numbers in arbitrary characteristic*, Theorem 8(1),
pp. 38–39. In degree zero restriction is injective on every nonempty
section of a preirreducible scheme for a locally constant sheaf. The
argument takes the germ at a geometric point of the actual section. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleBaseChange
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {X Y : Scheme.{0}} (f : Y ⟶ X)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ Y)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
local notation "M" => ModuleCat.{0} R

theorem restriction_germ :
    (ordinarySectionsPullback f).app F ≫ globalSectionGerm ((arithmeticPullback f (M)).obj F) p =
      globalSectionGerm F (p ≫ f) ≫ (arithmeticPullbackStalk f (M) p).inv.app F := by
  let P := Scheme.pointSmallEtale p
  let S := Scheme.pointSmallEtale (p ≫ f)
  let x : S.fiber.obj (baseObject X) := Over.homMk (p ≫ f) (Category.comp_id _)
  let y : P.fiber.obj (baseObject Y) := Over.homMk p (Category.comp_id _)
  let e := EtaleSpecialization.pointFibreIso f p
  let l := (terminalEtalePullback f).inv
  let G := (arithmeticPullback f (M)).obj F
  have hv : e.inv.app _ x = P.fiber.map l y := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (pullback.snd (𝟙 X) f)).mp
    exact (Over.w _).trans (Over.w _).symm
  have hg : globalSectionGerm F (p ≫ f) ≫ (arithmeticPullbackStalk f (M) p).inv.app F =
      ((smallEtaleModuleAdjunction f R).unit.app F).hom.app (op (baseObject X)) ≫
        P.toPresheafFiber _ (e.inv.app _ x) G.obj :=
    P.toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app _ e (M) F (baseObject X) x
  rw [hv, ← P.toPresheafFiber_w l y] at hg
  rw [hg]
  rw [ordinarySectionsPullback, Stacks.Sites.sectionsPullbackComparison_app]
  exact Category.assoc ..

include p in
theorem ordinaryRestriction_injective [PreirreducibleSpace X] {Q : ObjectProperty (ModuleCat.{0} R)}
    (lisse : F.IsLocallyConstantIn _ Q) : Function.Injective ((ordinarySectionsPullback f).app F) := by
  intro s t e
  apply globalSectionGerm_injective F (p ≫ f) lisse
  apply ((arithmeticPullbackStalk f (M) p).app F).toLinearEquiv.symm.injective
  exact (ConcreteCategory.congr_hom (restriction_germ f p F).symm s).trans
    ((congrArg (globalSectionGerm ((arithmeticPullback f (M)).obj F) p) e).trans
      (ConcreteCategory.congr_hom (restriction_germ f p F) t))

local notation "Γ" Z:arg => (sheafSections (Scheme.smallEtaleTopology Z) (M)).obj (op (baseObject Z))
attribute [local instance] EtaleNearbyCycles.pullback_finiteLimits
local instance (Z : Scheme.{0}) : PreservesFiniteLimits (Γ Z) := inferInstanceAs
  (PreservesFiniteLimits (sheafToPresheaf Z.smallEtaleTopology (M) ⋙
    (evaluation _ (M)).obj (op (baseObject Z))))

include p in
theorem degreeZeroRestriction_injective [PreirreducibleSpace X] {Q : ObjectProperty (ModuleCat.{0} R)}
    (lisse : F.IsLocallyConstantIn _ Q) : Function.Injective (derivedSectionsPullback f F 0) := by
  have e := DerivedComparison.deriveSquare_on_sections_zero (arithmeticPullback f (M)) (Γ X) (Γ Y) (ordinarySectionsPullback f (R := R)) F
  unfold derivedSectionsPullback
  rw [e]
  exact (ConcreteCategory.bijective_of_isIso ((Γ Y).toRightDerivedZero.app _)).injective.comp
    ((ordinaryRestriction_injective f p F lisse).comp
      (ConcreteCategory.bijective_of_isIso ((Γ X).rightDerivedZeroIsoSelf.hom.app F)).injective)

include p in
theorem limitRestriction_injective {J : Type} [SmallCategory J] [PreirreducibleSpace X]
    (D : J ⥤ Sheaf X.smallEtaleTopology (M)) {Q : ObjectProperty (M)}
    (lisse : ∀ n, (D.obj n).IsLocallyConstantIn _ Q) :
    Function.Injective (lim.map (Functor.whiskerLeft D (ordinarySectionsPullback f))) := by
  let u := Functor.whiskerLeft D (ordinarySectionsPullback f (R := R))
  have : ∀ n, Mono (u.app n) := fun n ↦
    (ModuleCat.mono_iff_injective _).mpr (ordinaryRestriction_injective f p _ (lisse n))
  have : Mono u := NatTrans.mono_of_mono_app u
  exact (ModuleCat.mono_iff_injective (lim.map u)).mp inferInstance

end DimensionGrowth.BettiPhaseGraph
