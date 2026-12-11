/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSelectorFrobenius
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksOpenTrace
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSheafCohomologyLinear

/-! Character spectra of the canonical Stacks Frobenius on an original
support selector, including every map in the integral coefficient tower. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable {k K Ω : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    [Field K] [Fintype K] [Field Ω] [Algebra K Ω] {X : Scheme.{0}}
    (D : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{0} (Integral k)))
    (f : X ⟶ Spec (.of K)) (J : CompactificationOf (Over.mk f))
    (p q : ℕ) [Fact p.Prime] [CharP K p] (card : Fintype.card K=p^q)
local notation "Λ" => Integral k
local notation "Sh" => Sheaf X.smallEtaleTopology (ModuleCat.{0} (Λ))
local notation "lift" => sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ))
local notation "H" i:arg => compactSupportSheafCohomology (Λ) f J Ω i
local notation "φ" i:arg => compactSupportSheafFrobenius (Λ) f J Ω p q card i
local notation "sp" => stacksComplexCharacterLimit ι ψ
local notation "atD" => (Functor.whiskeringLeft ℕᵒᵖ (Sh) (Sh)).obj D

def stacksSelectorRealization (i : ℤ) : (Sh ⥤ Sh) ⥤ ModuleCat.{1} ℂ :=
  (atD) ⋙ (Functor.whiskeringRight ℕᵒᵖ _ _).obj ((lift) ⋙ (H i)) ⋙ (sp)

omit [Fintype K] in
instance stacksSelectorRealization_additive (i : ℤ) : (stacksSelectorRealization ι ψ (Ω:=Ω) D f J i).Additive := by
  have := compactSupportSheafCohomology_additive (Λ) f J Ω i
  have : (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} (Λ)) ⥤ _).Additive := Functor.additive_of_preserves_binary_products _
  let e := ModuleCat.extendScalars.{0,0,1} (specialize k ι ψ)
  let d := ModuleCat.extendScalars.{0,0,1} ι
  have eAdj : e.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj _).isLeftAdjoint
  have ePres : PreservesBinaryBiproducts e := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have eAdd : e.Additive := Functor.additive_of_preservesBinaryBiproducts _
  have dAdj : d.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj _).isLeftAdjoint
  have dPres : PreservesBinaryBiproducts d := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have dAdd : d.Additive := Functor.additive_of_preservesBinaryBiproducts _
  change ((atD) ⋙ (Functor.whiskeringRight _ _ _).obj ((lift) ⋙ (H i)) ⋙ lim ⋙ e ⋙ d).Additive
  infer_instance

def stacksSelectorFrobenius (i : ℤ) : stacksSelectorRealization ι ψ (Ω:=Ω) D f J i ⟶
    stacksSelectorRealization ι ψ (Ω:=Ω) D f J i :=
  Functor.whiskerLeft (atD) (Functor.whiskerRight ((Functor.whiskeringRight ℕᵒᵖ _ _).map (Functor.whiskerLeft (lift) (φ i))) (sp))

local notation "G" i:arg => stacksSelectorRealization ι ψ (Ω:=Ω) D f J i
local notation "Fr" i:arg => stacksSelectorFrobenius ι ψ (Ω:=Ω) D f J p q card i

theorem stacksSelector_roots (T : OpenClosedCut X) (A B E : Sh ⥤ Sh) [E.Additive] (i : ℤ)
    (l r : (Sh ⥤ Sh) → Multiset ℂ)
    (ok : T.allLeaves (Λ) (fun V ↦ realizesRoots (G i) (Fr i) (A ⋙ V) (l V))
      (fun V ↦ realizesRoots (G i) (Fr i) (B ⋙ V) (r V)) E) :
    realizesRoots (G i) (Fr i) (T.select (Λ) A B ⋙ E) (T.leafSum (Λ) l r E) :=
  T.realizesRoots_select (Λ) A B E (G i) (Fr i) l r ok

end DimensionGrowth.Deligne
