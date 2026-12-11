/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericAffineExcisionGysin
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericAffineExcisionPullback
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionFibres

/-! The high-degree vanishing in the geometric parameter fibre groups used
in finite specialization, with the original total-space open complex. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
open BettiIncidenceBaseChange
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {X V Y : Scheme.{0}} (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (c : CompactificationOf (Over.mk f)) {k : Type} [Field k] [IsSepClosed k] [NeZero (2:k)]
    (g : Spec (.of k) ⟶ Y) (b : V ⟶ X)
local notation "gX" => pullback.fst f g
local notation "fK" => pullback.snd f g
local notation "cK" => c.baseChange (IsPullback.of_hasPullback f g)
local notation "S" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)
local notation "W" u:arg => (incidenceComplement (projectiveIncidence u)).toScheme

/-- Specialization tests the compact groups of the pullback of the original
open direct image. Parameter base change identifies the latter with the
fibre direct image. The spatial boundary calculation gives the other
exchange using the cartesian open square in the compactification. -/
theorem compactFibreGroup_zero_of_affineExcision {V' : Scheme.{0}} (b' : V' ⟶ pullback f g) (e : V' ⟶ V)
    (w : b' ≫ (gX) = e ≫ b) {n : ℕ} (u : Fin n → k) (h : W u ⟶ (cK).space) (t : V' ⟶ W u)
    [IsOpenImmersion t] (cart : IsPullback b' t (cK).immersion h)
    {Z : Scheme.{0}} (i : Z ⟶ (cK).space) [IsClosedImmersion i]
    (ranges : Set.range (cK).immersion.base = (Set.range i.base)ᶜ)
    (a : ℕ) (L : EtaleModules.{0,0} (ZMod (2^a)) V)
    (baseChange : ∀ q, IsIso ((higherBaseChangeMapAb (gX) b b' e w q).app
      ((etaleModuleForgetAb.{0,0} (ZMod (2^a)) V).obj L)))
    (boundary : let F := (etaleModuleInverseImage.{0,0} (ZMod (2^a)) e).obj L
      let G := (extensionByZero.{0,0} t).obj ((etaleModuleForgetAb.{0,0} (ZMod (2^a)) V').obj F)
      ∀ q, IsZero ((smallEtalePullbackAb i).obj (((smallEtalePushforwardAb h).rightDerived q).obj G)))
    (m : ℕ) (high : n < m) :
    IsZero (compactFibreGroup (ZMod (2^a)) f c g
      ((etaleModuleDerivedDirectImage.{0,0} (ZMod (2^a)) b).obj ((S).obj L)) (m:ℤ)) := by
  let Λ := ZMod (2^a)
  let F := (etaleModuleInverseImage.{0,0} Λ e).obj L
  let E := reverseSpatialExtensionExchangeIso i (cK).immersion ranges h b' t cart
    ((etaleModuleForgetAb.{0,0} Λ V').obj F) boundary
  have z := affineExcision_of_reverseExchange (fK) (cK) b' h t a n (incidenceComplement_binaryVanishing u a)
    F E m high
  let cmp := affineExcision_pullbackDirectImage b b' (gX) e w Λ L baseChange
  apply (compactFibreGroup_zero_iff Λ f c g _ (m:ℤ)).2
  exact z.of_iso (((derivedLowerShriek.{0,0} (fK) (cK) Λ) ⋙
    DerivedCategory.Plus.homologyFunctor _ (m:ℤ)).mapIso cmp)

end DimensionGrowth.BettiPhaseGraph.GenericFlag
