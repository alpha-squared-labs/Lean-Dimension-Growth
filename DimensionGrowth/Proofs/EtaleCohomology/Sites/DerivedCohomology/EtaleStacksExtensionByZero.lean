/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientPullback
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleDerivedFunctors
public import Mathlib.Algebra.Category.ModuleCat.Ulift

/-! Comparison of the extension by zero of a project module sheaf with
Stacks 03S3 on its lifted abelian coefficients. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EtaleSiteComparison
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] (R : Type) [CommRing R]
local notation "JX" => X.smallEtaleTopology
local notation "JY" => Y.smallEtaleTopology
local notation "U" => AddCommGrpCat.uliftFunctor.{1,0}
local notation "V" => forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}
local notation "W" => forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0} ⋙ AddCommGrpCat.uliftFunctor.{1,0}

local instance (S : Scheme.{0}) : HasSheafify S.smallEtaleTopology AddCommGrpCat.{1} :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance : (V).IsLeftAdjoint := inferInstanceAs
  ((ModuleCat.restrictScalars.{0} (Int.castRingHom R) ⋙ forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).IsLeftAdjoint)
local instance (S : Scheme.{0}) : S.smallEtaleTopology.HasSheafCompose (W) where
  isSheaf P h := GrothendieckTopology.HasSheafCompose.isSheaf (F := U) _
    (GrothendieckTopology.HasSheafCompose.isSheaf (F := V) P h)
local instance (S : Scheme.{0}) : S.smallEtaleTopology.PreservesSheafification (W) where
  le := by
    intro P Q f hf
    have := (smallEtaleCoefficientLiftProperties S).1
    exact S.smallEtaleTopology.W_of_preservesSheafification (U) _
      (S.smallEtaleTopology.W_of_preservesSheafification (V) f hf)

/-- Lifting the underlying abelian groups of a module sheaf, before or
after extension by zero, gives canonically isomorphic abelian sheaves. -/
def coefficientLiftStacksExtensionByZero :
    sheafCompose (JX) (V) ⋙ sheafCompose (JX) (U) ⋙ Stacks.EtaleCohomology.extensionByZero.{0,0} j ≅
      EtaleCompactSections.extensionByZero j R ⋙ sheafCompose (JY) (V) ⋙ sheafCompose (JY) (U) := by
  let m := (openSite j).sheafPullbackConstructionSheafComposeMate (ModuleCat.{0} R) (JX) (JY) (W)
  exact asIso m

local notation "Mlift" => ModuleCat.uliftFunctor.{1,0} R
local notation "Mod₀" => ModuleCat.{0} R
local notation "Mod₁" => ModuleCat.{1} R

/-- A sheaf of small modules is still a sheaf after lifting its module
universe. The underlying sheaf is the known abelian lift. -/
instance smallEtaleHasModuleLift (S : Scheme.{0}) :
    S.smallEtaleTopology.HasSheafCompose (Mlift) where
  isSheaf P h := by
    have hW : Presheaf.IsSheaf S.smallEtaleTopology (P ⋙ (W)) :=
      GrothendieckTopology.HasSheafCompose.isSheaf (F := W) P h
    rw [Presheaf.isSheaf_iff_isLimit] at hW ⊢
    exact fun _ D hD ↦ (hW D hD).map fun hc ↦ isLimitOfReflects (forget₂ Mod₁ AddCommGrpCat.{1}) hc

/-- Forgetting the lifted module structure detects the local isomorphisms
inverted by sheafification. On underlying abelian groups their preservation
is exactly the abelian coefficient comparison. -/
theorem smallEtaleModuleLiftPreservesSheafification (S : Scheme.{0}) :
    S.smallEtaleTopology.PreservesSheafification (Mlift) := by
  let J := S.smallEtaleTopology
  let V₁ := forget₂ Mod₁ AddCommGrpCat.{1}
  have : V₁.IsLeftAdjoint := inferInstanceAs
    ((ModuleCat.restrictScalars.{1} (Int.castRingHom R) ⋙ forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1}).IsLeftAdjoint)
  let e := sheafComposeNatIso J V₁ (sheafificationAdjunction J Mod₁)
    (sheafificationAdjunction J AddCommGrpCat.{1})
  refine ⟨?_⟩
  intro P Q f hf
  let g := Functor.whiskerRight f (Mlift)
  have h := J.W_of_preservesSheafification (W) f hf
  change J.W g
  rw [J.W_iff]
  have : IsIso ((sheafCompose J V₁).map ((presheafToSheaf J Mod₁).map g)) :=
    (NatIso.isIso_map_iff e g).mp ((J.W_iff _).mp h)
  exact isIso_of_reflects_iso _ (sheafCompose J V₁)

/-- Extension by zero in the coefficient category of the Stacks derived
compactification agrees, as a module sheaf, with the project's extension. -/
def coefficientLiftStacksModuleExtensionByZero :
    sheafCompose (JX) (Mlift) ⋙ Stacks.EtaleCohomology.etaleModuleExtensionByZero.{0,0} R j ≅
      EtaleCompactSections.extensionByZero j R ⋙ sheafCompose (JY) (Mlift) := by
  have := smallEtaleModuleLiftPreservesSheafification R Y
  letI (Z : Y.Etaleᵒᵖ) : PreservesColimitsOfShape (CostructuredArrow (openSite j).op Z) (Mlift) := by
    have : PreservesColimitsOfShape (CostructuredArrow (openSite j).op Z)
        ((Mlift) ⋙ forget₂ Mod₁ AddCommGrpCat.{1}) :=
      inferInstanceAs (PreservesColimitsOfShape _ (W))
    exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget₂ Mod₁ AddCommGrpCat.{1})
  exact asIso ((openSite j).sheafPullbackConstructionSheafComposeMate Mod₀ (JX) (JY) (Mlift))

/-- On a compactification, the Stacks inverse image of its extension by
zero is the lifted abelian coefficient sheaf used for geometric compact
cohomology. Both factors are natural in the original module sheaf. -/
def compactStacksCoefficientIso {T : Scheme.{0}} (f : T ⟶ Y)
    (F : Sheaf (JX) (ModuleCat.{0} R)) :
    (Stacks.EtaleCohomology.etaleAbelianInverseImage.{0,0} f).obj
      ((Stacks.EtaleCohomology.extensionByZero.{0,0} j).obj
        ((sheafCompose (JX) (U)).obj (underlyingAbelian F))) ≅
      (sheafCompose T.smallEtaleTopology (U)).obj ((arithmeticPullback f AddCommGrpCat.{0}).obj
        (underlyingAbelian ((EtaleCompactSections.extensionByZero j R).obj F))) :=
  (Stacks.EtaleCohomology.etaleAbelianInverseImage.{0,0} f).mapIso
      ((coefficientLiftStacksExtensionByZero j R).app F) ≪≫
    (coefficientLiftStacksInverseImage f).app _

end DimensionGrowth.EtaleSiteComparison
