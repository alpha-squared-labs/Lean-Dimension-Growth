/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualDerivedTorsor
import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.BoundednessTorsion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LocallyFreeProjectionFormula
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleRestrictionInverseImage
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryPlusNatIso

/-! The additive-cover test for the original twice-projected compact integral,
with the signed sheaf on the initial cell and restriction to the actual punctured open. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.ArtinSchreier
  Stacks.EtaleCohomology Stacks.ConstantSheaf Stacks.DerivedFunctor
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  hasSheafify_etaleModules_fourierKernel etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
variable (k : Type) [Field k] [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ] [IsNoetherianRing Λ]
    (χ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    {A : Type} [CommRing A] [Algebra k A] [Nontrivial A] (r : A)
    {U V S W : Scheme.{0}} [CompactSpace S] [QuasiSeparatedSpace S] (h : U ⟶ Spec (.of A)) [IsOpenImmersion h]
    (g : W ⟶ Spec (.of A)) (jg : CompactificationOf (Over.mk g))
    (f : U ⟶ S) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] (j : CompactificationOf (Over.mk f))
    (e : V ⟶ U) (a : V ⟶ Spec (.of (Stacks.ArtinSchreier.Ring k r)))
    (sq : IsPullback a e (coverHom k A r) h) (J : CompactificationOf (Over.mk (e ≫ f)))
local notation "X" => Spec (.of A)
local notation "I" w:arg => etaleModuleInverseImage.{0,0} Λ w
local notation "D" w:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ w
local notation "Sh" Y:arg => EtaleModules.{0,0} Λ Y
local notation "H" Y:arg n:arg => DerivedCategory.Plus.homologyFunctor (Sh Y) n
local notation "single" => DerivedCategory.Plus.singleFunctor (Sh W) 0
local notation "N" => affineFourierPhase k Λ χ B o r
local notation "G" => derivedLowerShriek.{0,0} g jg Λ
local notation "rest" => (etaleModuleRestriction.{0,0} Λ h).mapDerivedCategoryPlus
local notation "P" => derivedLowerShriek.{0,0} f j Λ
local notation "lisse" => IsFiniteTypeLocallyConstant Λ S.smallEtaleTopology
local notation "C₀" M:arg => (G).obj ((single).obj M)
local notation "Ct" M:arg => (G).obj ((single).obj (M ⊗ (I g).obj (N)))
local notation "K" M:arg => (D h).obj (C₀ M)
local notation "tw" => etaleModuleDerivedTensorRight Λ ((I h).obj (N)) (residualOpenPhase_exact k Λ χ B o r h)

omit [Nontrivial A] [IsNoetherianRing Λ] in
/-- On the punctured open, pulling back the twisted compact image agrees
with twisting the pulled-back untwisted image. -/
def residualOpenProjectedPhaseIso (M : EtaleModules.{0,0} Λ W) : (rest).obj (Ct M) ≅ (tw).obj (K M) := by
  have fr : IsLocallyFreeEtaleModule Λ (N) := isLocallyFreeEtaleModule_inverseImage Λ
    (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) r).toRingHom))
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ χ B o)
  have ex := isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ g fr)
  have := ex.1
  have := ex.2.1
  have := ex.2.2
  let z := (G).mapIso ((tensorRight ((I g).obj (N))).mapDerivedCategoryPlusObjSingleIso M).symm ≪≫
    (derivedLowerShriekProjectionIso g jg (N) fr).app ((single).obj M)
  let restIso := mapDerivedCategoryPlusNatIso (etaleModuleInverseImageRestrictionIso.{0,0} Λ h)
  exact (restIso.app (Ct M)).symm ≪≫ (D h).mapIso z ≪≫
    (etaleModuleDerivedInverseImageTensorRightIso Λ h (N) (affineFourierPhase_exact k Λ χ B o r)
      (residualOpenPhase_exact k Λ χ B o r h)).app (C₀ M)

include sq in
/-- The original open term for any signed input M is lisse if, on the
additive cover, the untwisted ordinary direct image layers have lisse compact
cohomology. Both compactifications are the ones appearing in the input. -/
theorem residualProjectedTwistLisse_of_additiveCover (M : EtaleModules.{0,0} Λ W) (ρ : ZMod 2 →+* Λ) (odd : ringChar k ≠ 2)
    (on : ∀ q i : ℤ, lisse (PhasePair.relativeCompactCohomology Λ (e ≫ f) J
      ((I e).obj ((I h).obj ((H (X) q).obj (C₀ M)))) i)) :
    ∀ i : ℤ, lisse ((H S i).obj ((P).obj ((rest).obj (Ct M)))) := by
  obtain ⟨n,bound⟩ := exists_isLE_derivedLowerShriek_of_isTorsionPlus Λ g jg
  have bot₀ : (C₀ M).IsGE 0 := isGE_derivedLowerShriek_obj Λ g jg _ 0
  have top₀ : (C₀ M).IsLE (0+(n:ℤ)) := by
    have le := bound ((single).obj M) (isTorsionPlus_of_finite Λ W _) 0 inferInstance
    exact (DerivedCategory.Plus.isLE_iff ..).mpr fun i high ↦ DerivedCategory.isZero_of_isLE _ (0+(n:ℤ)) i high
  let γ (q : ℤ) := etaleModuleDerivedInverseImagePlusHomologyIso Λ h (C₀ M) q
  have bot : (K M).IsGE 0 := (DerivedCategory.Plus.isGE_iff ..).mpr fun q lt ↦
    ((I h).map_isZero ((DerivedCategory.Plus.isGE_iff ..).mp bot₀ q lt)).of_iso (γ q)
  have top : (K M).IsLE (0+(n:ℤ)) := (DerivedCategory.Plus.isLE_iff ..).mpr fun q lt ↦
    ((I h).map_isZero ((DerivedCategory.Plus.isLE_iff ..).mp top₀ q lt)).of_iso (γ q)
  have openCoh := residualTwistedComplexLisse_of_additiveCover k Λ χ B o r h f j e a sq J ρ odd (K M) 0 n bot top
  have untwisted (q i : ℤ) : lisse (PhasePair.relativeCompactCohomology Λ (e ≫ f) J ((I e).obj ((H U q).obj (K M))) i) := by
    let Φ := (I e) ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLowerShriek.{0,0} (e ≫ f) J Λ ⋙ H S i
    exact isFiniteTypeLocallyConstant_congr _ _ (Φ.mapIso (γ q).symm) (on q i)
  intro i
  let z := residualOpenProjectedPhaseIso k Λ χ B o r h g jg M
  exact isFiniteTypeLocallyConstant_congr _ _ ((H S i).mapIso ((P).mapIso z.symm))
    (openCoh (fun q _ _ ↦ untwisted q) i)


local notation "torsor" => coverHom k A r
local notation "v" => pullback.snd (torsor) h

/-- Untwisted compact cohomology of the ordinary layers on the canonical
pullback of the Artin–Schreier cover. A single compactification serves all degrees. -/
@[expose] def UntwistedOpenTorsorLayers (M : EtaleModules.{0,0} Λ W) : Prop :=
  ∃ J : CompactificationOf (Over.mk ((v) ≫ f)), ∀ q i : ℤ,
    lisse (PhasePair.relativeCompactCohomology Λ ((v) ≫ f) J
      ((I (v)).obj ((I h).obj ((H (X) q).obj (C₀ M)))) i)

/-- The compact integral on the given open follows from the canonical
untwisted cover test, independently of the choice of its compactification. -/
theorem residualProjectedLisse_of_canonicalTorsor (M : EtaleModules.{0,0} Λ W)
    (ρ : ZMod 2 →+* Λ) (odd : ringChar k ≠ 2)
    (on : UntwistedOpenTorsorLayers k Λ r h g jg f M) :
    ∀ i : ℤ, lisse ((H S i).obj ((P).obj ((rest).obj (Ct M)))) := by
  obtain ⟨J,on⟩ := on
  exact residualProjectedTwistLisse_of_additiveCover k Λ χ B o r h g jg f j (v) (pullback.fst (torsor) h)
    (IsPullback.of_hasPullback (torsor) h) J M ρ odd on

end DimensionGrowth.Fourier
