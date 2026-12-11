/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteCutCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactLocalization
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.EtaleModuleFunctoriality

/-! Finiteness of the open term of compact localization on the prescribed
proper model, including opens which meet the boundary of the model. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom EtaleSiteComparison EtaleBaseChange EndpointOrthogonality
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] moduleCat_hasLimitsOfSize SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "res" X:arg => restrictCoeff X (Int.castRingHom R)
local notation "liftZ" X:arg => sheafCompose (Scheme.smallEtaleTopology X) (ModuleCat.uliftFunctor.{1,0} ℤ)
local notation "Zsh" X:arg => (res X) ⋙ (liftZ X)

private theorem extension_integerConstructible {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j]
    [IsNoetherian Y] (B : BigEtaleSite.{0}) (hX : B.Contains X) (hY : B.Contains Y) (F : ModSheaf X R)
    (hc : IsBigSiteConstructibleEtaleModule B (B.obj X hX) ℤ ((Zsh X).obj F)) :
    IsBigSiteConstructibleEtaleModule B (B.obj Y hY) ℤ ((Zsh Y).obj ((extensionByZero j R).obj F)) := by
  let Z := Scheme.IdealSheafData.vanishingIdeal (⟨(Set.range j)ᶜ,j.isOpenEmbedding.isOpen_range.isClosed_compl⟩ :
    TopologicalSpace.Closeds Y)
  have : IsClosedImmersion Z.subschemeι := inferInstance
  have : IsFinite Z.subschemeι := inferInstance
  have : IsLocallyNoetherian Y := IsNoetherian.toIsLocallyNoetherian
  let T := B.obj Z.subscheme (Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact Z.subschemeι hY)
  let i : T ⟶ B.obj Y hY := ObjectProperty.homMk Z.subschemeι
  let u : B.obj X hX ⟶ B.obj Y hY := ObjectProperty.homMk j
  have : TopologicalSpace.NoetherianSpace X := j.isOpenEmbedding.isInducing.noetherianSpace
  have : IsOpenImmersion (B.inclusion.map u) := inferInstanceAs (IsOpenImmersion j)
  have : IsClosedImmersion (B.inclusion.map i) := inferInstanceAs (IsClosedImmersion Z.subschemeι)
  have : CompactSpace (B.obj X hX).obj := inferInstanceAs (CompactSpace X)
  have : CompactSpace (B.obj Y hY).obj := inferInstanceAs (CompactSpace Y)
  have : QuasiSeparatedSpace (B.obj Y hY).obj := IsLocallyNoetherian.quasiSeparatedSpace (X := Y)
  have range : Set.range (B.inclusion.map u).base = (Set.range (B.inclusion.map i).base)ᶜ := by
    change Set.range j = (Set.range Z.subschemeι)ᶜ
    rw [Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]
    exact (compl_compl _).symm
  let e := (coefficientLiftStacksModuleExtensionByZero j ℤ).app ((res X).obj F) ≪≫
    (liftZ Y).mapIso ((compactRestrictScalarsIso j (Int.castRingHom R)).app F).symm
  exact IsBigSiteConstructibleEtaleModule.of_iso B ℤ e
    (isConstructibleEtaleModule_extensionByZero B ℤ u i range hc)

private theorem open_integerConstructible {Y : Scheme.{0}} (U : Y.Opens) (B : BigEtaleSite.{0})
    (hU : B.Contains U.toScheme) (hY : B.Contains Y) (F : ModSheaf Y R)
    (hc : IsBigSiteConstructibleEtaleModule B (B.obj Y hY) ℤ ((Zsh Y).obj F)) :
    IsBigSiteConstructibleEtaleModule B (B.obj U.toScheme hU) ℤ
      ((Zsh U.toScheme).obj ((etaleModuleOpenRestriction U.ι R).obj F)) := by
  let u : B.obj U.toScheme hU ⟶ B.obj Y hY := ObjectProperty.homMk U.ι
  let e := (liftedModuleInverseImage ℤ U.ι).app ((res Y).obj F) ≪≫ (liftZ U.toScheme).mapIso
    ((pullbackRestrictCoefficients U.ι (Int.castRingHom R)).app F ≪≫
      (res U.toScheme).mapIso ((arithmeticPullbackOpenRestriction M U.ι).app F))
  exact IsBigSiteConstructibleEtaleModule.of_iso B ℤ e (isConstructibleEtaleModule_inverseImage B ℤ u hc)

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} {f : X ⟶ Spec (.of K)}
    [LocallyOfFiniteType f] [QuasiCompact f] (C : TauCeti.Compactification f)
/-- The open piece of a localized compact group is finite in every degree
at every fixed torsion precision. No compatibility of the open with the
initial cut or with the compactification boundary is required. -/
theorem finiteCut_openCompact (L : ModSheaf X R ⥤ ModSheaf X R) [L.Additive] (cut : FourierFiniteCut L)
    (F : ModSheaf X R) (lc : F.IsLocallyConstantIn _ (fun E : ModuleCat.{0} R ↦ Finite E))
    (ℓ a : ℕ) [Fact ℓ.Prime] (ann : ℓ^a • 𝟙 F = 0) (U : C.Xbar.Opens) (d : ℕ) :
    Finite (moduleCohomology (openLocalization U.ι ((extensionByZero C.j R).obj (L.obj F))).X₁ d) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  have : CompactSpace C.Xbar := QuasiCompact.compactSpace_of_compactSpace C.p
  have : IsNoetherian C.Xbar := { __ := LocallyOfFiniteType.isLocallyNoetherian C.p }
  have : TopologicalSpace.NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact U.ι := quasiCompact_of_noetherianSpace_source _
  let B := BigEtaleSite.containing C.Xbar
  let hY := BigEtaleSite.contains_containing C.Xbar
  have : QuasiCompact C.j := quasiCompact_of_noetherianSpace_source C.j
  let hX := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact C.j hY
  let hU := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact U.ι hY
  let G := (extensionByZero C.j R).obj (L.obj F)
  let T := etaleModuleOpenRestriction U.ι R
  let A := TauCeti.Compactification.ofHom U.ι C.p (f := U.ι ≫ C.p) rfl
  let Xb := B.obj X hX
  have : IsNoetherian Xb.obj := inferInstanceAs (IsNoetherian X)
  have hc := finiteCut_integerConstructible B Xb L cut F lc
  have hG := extension_integerConstructible C.j B hX hY (L.obj F) hc
  have : (extensionByZero C.j R).Additive := (extensionByZeroAdjunction C.j).left_adjoint_additive
  have : T.Additive := T.additive_of_preserves_binary_products
  have aG : ℓ^a • 𝟙 G = 0 := coefficientAnnihilator_map (extensionByZero C.j R) (coefficientAnnihilator_map L ann)
  exact compactFinite_primePower A (T.obj G) ℓ a (coefficientAnnihilator_map T aG)
    B hU (open_integerConstructible U B hU hY G hG) d

variable {k : Type} [Field k] [Fintype k]
local notation "Λ" => Integral k

/-- On a cut dyadic tower the actual open groups at every finite level
are finite. Exactness through the inverse limit does not require an
extra finiteness assumption on these groups. -/
theorem finiteCut_localization_finrank (F : ℕᵒᵖ ⥤ ModSheaf X (Λ))
    (L : ModSheaf X (Λ) ⥤ ModSheaf X (Λ)) [L.Additive] (cut : FourierFiniteCut L)
    (lc : ∀ i, (F.obj i).IsLocallyConstantIn _ (fun E : ModuleCat.{0} (Λ) ↦ Finite E))
    (ann : ∀ i, 2^i.unop • 𝟙 (F.obj i) = 0) (U : C.Xbar.Opens) (d : ℕ)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    let T := F ⋙ L
    let Z := localizationCohomology (T ⋙ extensionByZero C.j (Λ)) U d
    let E := ModuleCat.extendScalars (specialize k ι ψ)
    Module.Finite Coeff (E.obj (limit Z.X₁)) → Module.Finite Coeff (E.obj (limit Z.X₃)) →
      Module.Finite Coeff (E.obj (limit (T ⋙ fourierCompactModuleFunctor C.j (Λ) d))) ∧
      finrank Coeff (E.obj (limit (T ⋙ fourierCompactModuleFunctor C.j (Λ) d))) ≤
        finrank Coeff (E.obj (limit Z.X₁)) + finrank Coeff (E.obj (limit Z.X₃)) := by
  intro T Z E left right
  apply compactLocalization_finrank U d C.j T ι ψ _ left right
  intro i
  letI : Finite (moduleCohomology (openLocalization U.ι ((T ⋙ extensionByZero C.j (Λ)).obj i)).X₁ d) :=
    finiteCut_openCompact C L cut (F.obj i) (lc i) 2 i.unop (ann i) U d
  exact Finite.of_injective _ (localizationOpenLevel (T ⋙ extensionByZero C.j (Λ)) U d i).toLinearEquiv.injective

end DimensionGrowth.BettiPhaseGraph
