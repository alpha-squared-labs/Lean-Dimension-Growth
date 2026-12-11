/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
public import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleDenseSubsite
public import Mathlib.Algebra.Module.ZMod
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierFilteredCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.ModuleSheafPresentationColimits
public import StacksFrontier.CategoryTheory.Sites.SheafComposeColimits

/-! In the affine input to `Claim.fourierSupport`, the single critical degree need only be
tested on finite presentations. Stacks 093C supplies the presentation
on the bounded site and 03Q5 computes its colimit on the original site. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab₁" => AddCommGrpCat.{1}
variable (X : Scheme.{0}) [CompactSpace X] [QuasiSeparatedSpace X]
local notation "J" => X.smallEtaleTopology

local instance fourierFinitePresentationHasExt : HasExt.{1} (Sheaf (J) Ab₁) := by
  have := Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse X
  exact IsGrothendieckAbelian.hasExt _

variable (m d : ℕ)
local notation "site" => BigEtaleSite.containing X
local notation "mem" => BigEtaleSite.contains_containing X
local notation "boundX" => (site).obj X (mem)
local notation "J₀" => SmallEtale.topology (site) X (mem)
local notation "Λ" => ULift.{1} (ZMod m)
local notation "M₁" => ModuleCat.{1} (Λ)
local instance fourierFinitePresentationHasLimits : HasLimitsOfSize.{0,0} M₁ := hasLimitsOfSizeOfUnivLE _
local notation "equivₘ" => SmallEtale.sheafEquiv (site) X (mem) M₁
local notation "forgetₘ" => sheafCompose (J) (forget₂ M₁ Ab₁)

/-- The group uses the transport of the specified finitely presented module
to Mathlib's small étale site, with its original scalar ring. -/
@[expose] def FourierFinitePresentationCritical : Prop :=
  ∀ M : Sheaf (J₀) M₁, HasFiniteShriekPresentation (site) (boundX) (Λ) (IsQCQSEtaleObject (site) (boundX)) M →
    Subsingleton (Sheaf.H.{1} ((forgetₘ).obj ((equivₘ).functor.obj M)) (d+1))

/-- Vanishing on finitely presented coefficients is equivalent to vanishing
on all module sheaves over the original ring in that degree. -/
theorem fourierZModCritical_iff_finitePresentationCritical (pos : 0 < m) :
    (∀ M : Sheaf (J) (ModuleCat.{1} (ZMod m)), Subsingleton (Sheaf.H.{1}
      ((sheafCompose (J) (forget₂ (ModuleCat.{1} (ZMod m)) Ab₁)).obj M) (d+1))) ↔
      FourierFinitePresentationCritical X m d := by
  have : NeZero m := ⟨pos.ne'⟩
  have : IsNoetherianRing (Λ) := isNoetherianRing_of_ringEquiv (ZMod m) ULift.ringEquiv.symm
  constructor
  · intro test M _
    exact test ((sheafCompose (J) (ModuleCat.restrictScalars.{1}
      (ULift.ringEquiv.symm.toRingHom : ZMod m →+* (Λ)))).obj ((equivₘ).functor.obj M))
  · intro test M
    have : CompactSpace (boundX).obj := ‹CompactSpace X›
    have : QuasiSeparatedSpace (boundX).obj := ‹QuasiSeparatedSpace X›
    let M' : Sheaf (J) M₁ := (sheafCompose (J) (ModuleCat.restrictScalars.{1} (ULift.ringEquiv.toRingHom : (Λ) →+* ZMod m))).obj M
    let N := (equivₘ).inverse.obj M'
    obtain ⟨I,cat,filt,D,legs,⟨hc⟩,cons⟩ :=
      moduleSheavesAreFilteredColimitsOfPresentations (site) (boundX) (Λ) N
    let A := (equivₘ).functor ⋙ (forgetₘ)
    have : (ModuleCat.restrictScalars.{1} (Int.castRingHom (Λ))).IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{0,0,1} (Int.castRingHom (Λ))).isLeftAdjoint
    have : (forget₂ M₁ Ab₁).IsLeftAdjoint := inferInstanceAs
      ((ModuleCat.restrictScalars.{1} (Int.castRingHom (Λ)) ⋙ forget₂ (ModuleCat.{1} ℤ) Ab₁).IsLeftAdjoint)
    have : PreservesColimitsOfShape I (forgetₘ) := preservesColimitsOfShape_sheafCompose (J) _ I
    have van := fourierFilteredCohomology_vanish X (isColimitOfPreserves A hc) (d+1) (fun i ↦ test _ (cons i))
    let cmp := ((forgetₘ) ⋙ Sheaf.functorH.{1,1,0,1} (J) (d+1)).mapIso ((equivₘ).counitIso.app M')
    exact ⟨fun x y ↦ cmp.symm.addCommGroupIsoToAddEquiv.injective (van.elim _ _)⟩

end DimensionGrowth
