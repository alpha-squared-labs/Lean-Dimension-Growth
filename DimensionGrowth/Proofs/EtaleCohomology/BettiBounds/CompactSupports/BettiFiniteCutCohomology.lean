/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiConstructibleCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteLisseLevels
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityTorsionCoefficientDiagram
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiPrimePowerCompactInput
import Mathlib.Algebra.Module.ZMod

/-! Finiteness of the compact groups at a fixed precision, before taking
any inverse limit. Descent of constructibility along ℤ → ℤ/ℓᵃ
allows the original group ring to vary with the finite field. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom EtaleSiteComparison EtaleBaseChange EndpointOrthogonality
open ArtinSchreierTwist.FiniteCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "res" X:arg => restrictCoeff X (Int.castRingHom R)
local notation "liftM" S:arg X:arg => sheafCompose (Scheme.smallEtaleTopology X) (ModuleCat.uliftFunctor.{1,0} S)
local notation "liftZ" X:arg => sheafCompose (Scheme.smallEtaleTopology X) (ModuleCat.uliftFunctor.{1,0} ℤ)

private theorem finiteLisse_restrictInt {X : Scheme.{0}} (F : ModSheaf X R)
    (lc : F.IsLocallyConstantIn _ (fun E : ModuleCat.{0} R ↦ Finite E)) :
    ((res X).obj F).IsLocallyConstantIn _ (ModuleCat.isFG ℤ) := by
  let h := Int.castRingHom R
  apply (((res X).obj F).isLocallyConstantIn_iff _).mpr
  intro U
  apply X.smallEtaleTopology.superset_covering _ ((F.isLocallyConstantIn_iff _).mp lc U)
  intro V g hg
  obtain ⟨E,finite,⟨e⟩⟩ := (locallyConstantSieve_arithmetic M F _ g).mp hg
  let E' := (ModuleCat.restrictScalars h).obj E
  have : Finite E' := finite
  refine (locallyConstantSieve_arithmetic _ _ (ModuleCat.isFG ℤ) g).mpr ⟨E',Module.Finite.of_finite,⟨?_⟩⟩
  exact (pullbackRestrictCoefficients V.hom h).app F ≪≫ (res V.left).mapIso e ≪≫
    (constantCommuteCompose V.left.smallEtaleTopology (ModuleCat.restrictScalars.{0} h)).app E

/-- Constructibility after passing from the group-ring coefficients to
abelian groups, even though the integral group ring is infinite over ℤ. -/
theorem finiteCut_integerConstructible (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj]
    (L : ModSheaf X.obj R ⥤ ModSheaf X.obj R) (cut : FourierFiniteCut L)
    (F : ModSheaf X.obj R) (lc : F.IsLocallyConstantIn _ (fun E : ModuleCat.{0} R ↦ Finite E)) :
    IsBigSiteConstructibleEtaleModule B X ℤ ((liftZ X.obj).obj ((res X.obj).obj (L.obj F))) := by
  obtain ⟨s,hs⟩ := cut
  apply openTests_constructible ℤ B X _ s
  intro Y f dec
  let h := Int.castRingHom R
  let e := (pullbackRestrictCoefficients f h).app (L.obj F)
  rcases hs f dec with on | off
  · exact .inl ((finiteLisse_restrictInt _ ((arithmeticPullback_locallyConstant M f F lc).of_iso
      (on F).some.symm)).of_iso e.symm)
  · exact .inr (((res Y).map_isZero (off F)).of_iso e)

variable {X : Scheme.{0}}

/-- The residue module structure on each section of the small sheaf, including
for a one-element coefficient ring. -/
@[no_expose] def residueSheaf (F : ModSheaf X R) (m : ℕ) (ann : m • 𝟙 F = 0) :
    ModSheaf X (ZMod m) := by
  let A := underlyingAbelian F
  have kill (U : X.Etaleᵒᵖ) (x : A.obj.obj U) : m • x = 0 :=
    congrArg (fun g : F ⟶ F ↦ g.hom.app U x) ann
  let modU (U : X.Etaleᵒᵖ) := AddCommGroup.zmodModule (kill U)
  let G : X.Etaleᵒᵖ ⥤ ModuleCat.{0} (ZMod m) := {
    obj U := @ModuleCat.of (ZMod m) _ (A.obj.obj U) _ (modU U)
    map {U V} g := by
      letI := modU U
      letI := modU V
      exact ModuleCat.ofHom ((A.obj.map g).hom.toZModLinearMap m)
    map_id U := by ext x; exact congrArg (fun h ↦ h x) (A.obj.map_id U)
    map_comp f g := by ext x; exact congrArg (fun h ↦ h x) (A.obj.map_comp f g) }
  refine ⟨G,?_⟩
  rw [Presheaf.isSheaf_iff_isLimit]
  intro U S cover
  have h := (Presheaf.isSheaf_iff_isLimit _ _).mp A.property S cover
  exact h.map fun a ↦ isLimitOfReflects (forget₂ (ModuleCat.{0} (ZMod m)) AddCommGrpCat.{0}) a

private def residueIntegralIso (F : ModSheaf X R) (m : ℕ) (ann : m • 𝟙 F = 0) :
    (restrictCoeff X (Int.castRingHom (ZMod m))).obj (residueSheaf F m ann) ≅ (res X).obj F := by
  let H := sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0})
  exact H.preimageIso (Iso.refl _)

/-- Constructibility of the lifted finite-exponent group sheaf suffices
for constructibility over its residue ring. -/
theorem residueSheaf_constructible (F : ModSheaf X R) (m : ℕ) [NeZero m] (ann : m • 𝟙 F = 0)
    (B : BigEtaleSite.{0}) (hb : B.Contains X)
    (hc : IsBigSiteConstructibleEtaleModule B (B.obj X hb) ℤ ((liftM ℤ X).obj ((res X).obj F))) :
    IsBigSiteConstructibleEtaleModule B (B.obj X hb) (ZMod m) ((liftM (ZMod m) X).obj (residueSheaf F m ann)) := by
  let h := Int.castRingHom (ZMod m)
  let H := sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1})
  let e : (sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars.{1} h)).obj
      ((liftM (ZMod m) X).obj (residueSheaf F m ann)) ≅ (liftM ℤ X).obj ((res X).obj F) :=
    H.preimageIso (Iso.refl _)
  exact residueConstructible_of_integer B (B.obj X hb) m _ (IsBigSiteConstructibleEtaleModule.of_iso B ℤ e.symm hc)

variable {K : Type} [Field K] [IsAlgClosed K] {f : X ⟶ Spec (.of K)}
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] (C : TauCeti.Compactification f)

/-- All compact groups are finite for a constructible prime-power sheaf.
The comparison is with the actual compactification and the original
coefficient ring, in every cohomological degree. -/
theorem compactFinite_primePower (F : ModSheaf X R) (ℓ a : ℕ) [Fact ℓ.Prime] (ann : ℓ^a • 𝟙 F = 0)
    (B : BigEtaleSite.{0}) (hb : B.Contains X)
    (hc : IsBigSiteConstructibleEtaleModule B (B.obj X hb) ℤ ((liftM ℤ X).obj ((res X).obj F))) (d : ℕ) :
    Finite ((fourierCompactModuleFunctor C.j R d).obj F) := by
  let m := ℓ^a
  let S := ZMod m
  let G := residueSheaf F m ann
  let J := stacksCompactification C
  let D := (compactlySupportedCohomologyGroup.{0,0} K f J S (d : ℤ)).obj ((liftedSingle S X).obj G)
  have pos : 0 < m := pow_pos (Fact.out : ℓ.Prime).pos a
  have : NeZero m := ⟨pos.ne'⟩
  have hg := residueSheaf_constructible F m ann B hb hc
  have : Module.Finite S D :=
    primePowerCompactSingle B (B.obj X hb) f J ℓ a _ hg d
  have : Finite D := Module.finite_of_finite S
  let e := (fourierCompactModule_restrictScalars C.j (Int.castRingHom R) F d).symm ≪≫
    (fourierCompactModuleFunctor C.j ℤ d).mapIso (residueIntegralIso F m ann).symm ≪≫
    fourierCompactModule_restrictScalars C.j (Int.castRingHom S) G d
  let cmp : ↑((fourierCompactModuleFunctor C.j R d).obj F) ≃+ ↑D := e.toLinearEquiv.toAddEquiv.trans
    (compactCohomologyDerivedEquiv S K f J G d)
  exact Finite.of_injective _ cmp.injective

/-- Every finite-cut coefficient at a prime-power precision has finite
compact cohomology in every degree on the chosen compactification. -/
theorem compactFinite_of_finiteCut (L : ModSheaf X R ⥤ ModSheaf X R) [L.Additive]
    (cut : FourierFiniteCut L) (F : ModSheaf X R) (lc : F.IsLocallyConstantIn _ (fun E : ModuleCat.{0} R ↦ Finite E))
    (ℓ a : ℕ) [Fact ℓ.Prime] (ann : ℓ^a • 𝟙 F = 0) (d : ℕ) :
    Finite ((fourierCompactModuleFunctor C.j R d).obj (L.obj F)) := by
  let B := BigEtaleSite.containing X
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  let Xb := B.obj X (BigEtaleSite.contains_containing X)
  have : IsNoetherian Xb.obj := inferInstanceAs (IsNoetherian X)
  have hc := finiteCut_integerConstructible B Xb L cut F lc
  exact compactFinite_primePower C (L.obj F) ℓ a (coefficientAnnihilator_map L ann)
    B (BigEtaleSite.contains_containing X) hc d

end DimensionGrowth.BettiPhaseGraph
