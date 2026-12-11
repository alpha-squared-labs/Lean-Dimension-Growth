/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineTopCompactSupportRankOne
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Geometric compact cohomology of the affine line with finite constant
coefficients, calculated over a common integral coefficient ring. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.ArtinSchreier
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable (L : Type) [Field L] [Fintype L] (Ω : Type) [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    (j : CompactificationOf (Over.mk (affineLineStructureMap L)))
local notation "line" => affineLineStructureMap L
local notation "X" => Spec (.of (Polynomial L))

/-- Compact cohomology with the constant module as variable. -/
abbrev affineConstantCohomology (R : Type) [CommRing R] (i : ℤ) :=
  affineLineConstantSheaf L R ⋙ compactSupportSheafCohomology R (line) j Ω i

variable {O R : Type} [CommRing O] [CommRing R] (ρ : O →+* R)
local notation "res" => ModuleCat.restrictScalars.{1} ρ
local notation "H" S:arg i:arg => affineConstantCohomology L Ω j S i

/-- The constant sheaf of a module commutes with restriction of scalars. -/
def affineConstantSheafRestriction (M : ModuleCat.{1} R) :
    (etaleModuleRestrictScalars ρ (X)).obj ((affineLineConstantSheaf L R).obj M) ≅
      (affineLineConstantSheaf L O).obj ((res).obj M) := by
  let J := (X).smallEtaleTopology
  have : J.PreservesSheafification (res) := by
    have : HasLimitsOfSize.{1,1} (ModuleCat.{1} R) := ModuleCat.hasLimitsOfSize.{1,1,1,0}
    have : HasLimitsOfSize.{1,1} (ModuleCat.{1} O) := ModuleCat.hasLimitsOfSize.{1,1,1,0}
    have : ∀ V : (X).Etale, PreservesColimitsOfShape (J.Cover V)ᵒᵖ (forget (ModuleCat.{1} R)) :=
      fun V ↦ Stacks.ModuleSheaf.preservesColimitsOfShape_forget_moduleCat.{1,0,1,0} R J V
    have : ∀ V : (X).Etale, PreservesColimitsOfShape (J.Cover V)ᵒᵖ (forget (ModuleCat.{1} O)) :=
      fun V ↦ Stacks.ModuleSheaf.preservesColimitsOfShape_forget_moduleCat.{1,0,1,0} O J V
    exact GrothendieckTopology.instPreservesSheafification J (res)
  exact (constantCommuteCompose J (res)).app M

/-- Compare finite coefficients with their restriction to the common ring. -/
def affineConstantCohomologyRestriction (M : ModuleCat.{1} R) (i : ℤ) :
    (res).obj ((H R i).obj M) ≅ (H O i).obj ((res).obj M) := by
  exact compactSupportSheafCohomologyRestrictScalarsIso ρ (line) j Ω _ i ≪≫
    (compactSupportSheafCohomology O (line) j Ω i).mapIso (affineConstantSheafRestriction L ρ M)

variable [Finite R] (unit : IsUnit (Fintype.card L : R))

include unit in
theorem affineConstant_restricted_vanishes (M : ModuleCat.{1} R) [Finite M] (i : ℤ) (hi : i ≠ 2) :
    Subsingleton ((H O i).obj ((res).obj M)) := by
  have h := subsingleton_compactSupportSheafCohomology_constantSheaf_affineLine L R Ω unit j i hi M
  have : Subsingleton ↑((res).obj ((H R i).obj M)) := h
  exact Equiv.subsingleton (affineConstantCohomologyRestriction L Ω j ρ M i).toLinearEquiv.toEquiv.symm

include unit in
/-- Top compact cohomology sends surjections between these finite
coefficients to surjections, also when computed over the integral ring. -/
theorem affineConstant_restricted_surjective {M N : ModuleCat.{1} R} [Finite M]
    (f : M ⟶ N) (hf : Function.Surjective f) :
    Function.Surjective (((res) ⋙ H O 2).map f) := by
  let K := LinearMap.ker f.hom
  let T := ModuleCat.shortComplexOfCompEqZero K.subtype f.hom (by ext x; exact x.property)
  have hT := ModuleCat.shortComplex_shortExact T (LinearMap.exact_subtype_ker_map f.hom) K.injective_subtype hf
  have : PreservesFiniteColimits (affineLineConstantSheaf L O) := by
    have := (constantSheafAdj (X).smallEtaleTopology (ModuleCat.{1} O) (isTerminalEtaleMkId (X))).leftAdjoint_preservesColimits
    infer_instance
  let F := (res) ⋙ affineLineConstantSheaf L O
  have : Finite T.X₁ := inferInstanceAs (Finite K)
  exact surjective_compactSupportSheafCohomology_map_of_shortExact O (line) j Ω
    (hT.map_of_exact F) 2 3 (by decide)
    (affineConstant_restricted_vanishes L Ω j ρ unit T.X₁ 3 (by decide))

include unit in
/-- The degree-two line with its original scalar action is a regular
rank-one module at every finite precision. -/
theorem affineConstant_restricted_rankOne :
    let U := ModuleCat.of R (ULift.{1} R)
    Nonempty ((res).obj U ≅ (H O 2).obj ((res).obj U)) := by
  intro U
  obtain ⟨e⟩ := nonempty_linearEquiv_compactSupportSheafCohomology_two_constantSheaf_affineLine L R Ω unit j
  exact ⟨(res).mapIso ((ULift.moduleEquiv.trans e.symm).toModuleIso) ≪≫
    affineConstantCohomologyRestriction L Ω j ρ U 2⟩

end DimensionGrowth.BettiPhaseGraph
