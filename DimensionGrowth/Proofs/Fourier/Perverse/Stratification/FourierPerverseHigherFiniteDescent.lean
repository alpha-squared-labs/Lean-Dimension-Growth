/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseStratumFiniteDirect
import all DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericAlteration
import StacksFrontier.Homology.DerivedIndexing.Basic

/-! Ordinary higher direct images on a dense open dominated by a finite
surjection. The cokernel of the adjunction unit costs one lower degree. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Λ" => ZMod ℓ
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (Λ) f
local notation "E" T:arg => unitSheaf (X := T) ℓ

/-- For a finite surjection over a nonempty open in S, pass to a smaller
nonempty open where its direct image of the residue field is lisse. On that
open, finiteness upstairs in degree q+1 and finiteness for local systems in
degree q imply finiteness of the original residue unit in degree q+1.
The finite cover may ramify and may have degree divisible by ℓ. -/
theorem denseOpen_higherResidue_of_finiteSurjection {S Y U T : Scheme.{0}}
    [IsNoetherian S] [IsIntegral S] [Nonempty U] [IsNoetherian Y]
    (j : S ⟶ Y) (s : U ⟶ S) [IsOpenImmersion s] (v : T ⟶ U) [IsFinite v] [Surjective v] (q : ℕ)
    (lower : ∀ (O : U.Opens), (O : Set U).Nonempty → ∀ L : EtaleModules.{0,0} (Λ) O.toScheme,
      Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Λ) O.toScheme.smallEtaleTopology L →
      IsConstructibleEtaleModule (Λ) (((D (O.ι ≫ s ≫ j)).rightDerived q).obj L))
    (upper : ∀ (O : U.Opens), (O : Set U).Nonempty →
      IsConstructibleEtaleModule (Λ) (((D (pullback.fst v O.ι ≫ v ≫ s ≫ j)).rightDerived (q+1)).obj
        (E (pullback v O.ι)))) :
    ∃ O : U.Opens, (O : Set U).Nonempty ∧
      IsConstructibleEtaleModule (Λ) (((D (O.ι ≫ s ≫ j)).rightDerived (q+1)).obj (E O.toScheme)) := by
  have : IsNoetherian U := alterationOpenNoetherian s
  have : IsIntegral U := isIntegral_of_isOpenImmersion s
  let B := (D v).obj (E T)
  have cb : IsConstructibleEtaleModule (Λ) B := alterationFiniteUnit ℓ v
  obtain ⟨O,no,loc,_⟩ := exists_opens_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule (Λ) cb cb
  refine ⟨O,no,?_⟩
  let g := O.ι ≫ s ≫ j
  let b := pullback.fst v O.ι
  let u := pullback.snd v O.ι
  have : IsFinite u := inferInstanceAs (IsFinite (pullback.snd v O.ι))
  have : Surjective u := inferInstanceAs (Surjective (pullback.snd v O.ι))
  let M := ModuleCat.of (Λ) (ULift.{1} (Λ))
  have fg : Module.Finite (Λ) M := Module.Finite.equiv (ULift.moduleEquiv (R:=Λ) (M:=Λ)).symm
  let C := E (pullback v O.ι)
  let e : (I O.ι).obj B ≅ (D u).obj C :=
    etaleModuleInverseImageDirectImageIsoOfIsFinite (Λ) v O.ι b u (IsPullback.of_hasPullback _ _) (E T) ≪≫
      (D u).mapIso ((etaleModuleInverseImageConstantIso.{0,0} (Λ) b).app M)
  let a := (etaleModuleInverseImageAdj.{0,0} (Λ) u).unit.app (E O.toScheme)
  have : Mono a := mono_etaleModuleInverseImageAdj_unit_app (Λ) u _
  let h := a ≫ (D u).map ((etaleModuleInverseImageConstantIso.{0,0} (Λ) u).app M).hom
  have : Mono h := inferInstanceAs (Mono (a ≫ (D u).map ((etaleModuleInverseImageConstantIso.{0,0} (Λ) u).app M).hom))
  let K := ShortComplex.mk h (cokernel.π h) (cokernel.condition h)
  have ex : K.ShortExact := ⟨ShortComplex.exact_cokernel _⟩
  have lc := Stacks.ConstantSheaf.isFiniteTypeLocallyConstantModuleSheaf_cokernel.{0,1,0,0} _ (Λ) h
    (Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_constantSheaf _ M fg)
    (isLocallyConstantWith_of_iso.{0} (Λ) _ e loc)
  let Q := IsConstructibleEtaleModule (X := Y) (Λ)
  have : Q.IsSerreClass := constructibleSerre (Λ) Y
  let δ := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (D g)
  apply Q.prop_X₂_of_exact (δ.exact_δ₂ ex q)
  · exact lower O no K.X₃ lc
  · apply Q.prop_of_iso (finitePrefix_rightDerivedDirectImageIso (Λ) u g C (q+1))
    have fac : u ≫ g = b ≫ v ≫ s ≫ j := by
      simp only [g,u,b,← Category.assoc,pullback.condition]
    exact fac ▸ upper O no

end DimensionGrowth.Fourier
