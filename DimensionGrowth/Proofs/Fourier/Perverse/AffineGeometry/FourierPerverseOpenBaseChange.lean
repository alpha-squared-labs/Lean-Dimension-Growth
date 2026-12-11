/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseFiniteBoundaryLeray
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.ModuleBaseChangeFromAbelian
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.ModuleSingleBaseChangeFromAbelian
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.EtaleBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.RelativeAffineLineCompactSupport
import StacksFrontier.Homology.DerivedIndexing.Basic
import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedSquareTransComposition

/-! Finite-boundary detection after shrinking the base, on the original module sheaves. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (Λ : Type) [CommRing Λ]
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "A" S:arg => EtaleModules.{0,0} Λ S
local notation "H" S:arg q:arg => DerivedCategory.Plus.homologyFunctor (A S) q

/-- Restriction of every ordinary higher direct image of an arbitrary
module sheaf to an open agrees with the higher direct image on that open. -/
def openBaseChange_higherDirectImage {V X V' X' : Scheme.{0}} (f : V ⟶ X)
    (u : X' ⟶ X) [IsOpenImmersion u] (v : V' ⟶ V) (f' : V' ⟶ X')
    (sq : IsPullback v f' f u) (F : A V) (q : ℕ) :
    (I u).obj (((D f).rightDerived q).obj F) ≅ ((D f').rightDerived q).obj ((I v).obj F) := by
  let M := (DerivedCategory.Plus.singleFunctor (A V) 0).obj F
  let bc := (etaleModuleDerivedBaseChange.{0,0} Λ f f' u v sq.w.symm).app M
  have : IsIso bc := isIso_etaleModuleDerivedBaseChange_app_single_of_isIso_smallEtaleDerivedBaseChangeAb Λ f sq F
    (isIso_smallEtaleDerivedBaseChangeAb_app_single_of_forall u f f' v sq.w.symm _
      (fun r ↦ isIso_higherBaseChangeMapAb_app_of_isOpenImmersion sq.flip r _))
  exact (I u).mapIso ((Stacks.DerivedIndexing.rightDerivedIso (D f) q).app F) ≪≫
    etaleModuleInverseImageHomologyIso Λ u ((D f).rightDerivedFunctorPlus.obj M) (q:ℤ) ≪≫
    (H X' (q:ℤ)).mapIso (asIso bc) ≪≫
    (H X' (q:ℤ)).mapIso ((D f').rightDerivedFunctorPlus.mapIso
      ((I v).mapDerivedCategoryPlusObjSingleIso F)) ≪≫
    ((Stacks.DerivedIndexing.rightDerivedIso (D f') q).app _).symm

variable [Finite Λ]

/-- Over an open in the base, it suffices to check the original composite
on that open and the direct image on the good part of its proper model.
The residual closed scheme over this open may be finite and nonreduced. -/
theorem higherDirectImages_restrict_of_finiteBoundary {V X S V' X' S' U Z : Scheme.{0}}
    [IsNoetherian X'] [IsNoetherian S'] (j : V ⟶ X) (b : X ⟶ S) (u : S' ⟶ S) [IsOpenImmersion u]
    (w : X' ⟶ X) [IsOpenImmersion w] (b' : X' ⟶ S') [IsProper b'] (v : V' ⟶ V) (j' : V' ⟶ X')
    (sqj : IsPullback v j' j w) (sqb : IsPullback w b' b u)
    (g : U ⟶ X') [IsOpenImmersion g] (i : Z ⟶ X') [IsClosedImmersion i] [IsFinite (i ≫ b')]
    (comp : Set.range g.base = (Set.range i.base)ᶜ)
    (F : A V) (onOpen : ∀ q : ℕ, IsConstructibleEtaleModule Λ
      ((I g).obj ((I w).obj (((D j).rightDerived q).obj F))))
    (onBase : ∀ q : ℕ, IsConstructibleEtaleModule Λ ((I u).obj (((D (j ≫ b)).rightDerived q).obj F)))
    (q : ℕ) : IsConstructibleEtaleModule Λ ((I w).obj (((D j).rightDerived q).obj F)) := by
  let e (r : ℕ) := openBaseChange_higherDirectImage Λ j w v j' sqj F r
  apply (IsConstructibleEtaleModule Λ).prop_of_iso (e q).symm
  apply higherDirectImages_of_finiteBoundary Λ j' b' g i comp
  · exact fun r ↦ (IsConstructibleEtaleModule Λ).prop_of_iso ((I g).mapIso (e r)) (onOpen r)
  · intro r
    let cmp := openBaseChange_higherDirectImage Λ (j ≫ b) u v (j' ≫ b') (sqj.paste_vert sqb) F r
    exact (IsConstructibleEtaleModule Λ).prop_of_iso cmp (onBase r)

end DimensionGrowth.Fourier
