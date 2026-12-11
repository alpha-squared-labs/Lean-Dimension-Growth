/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleJointFrobenius

/-! The simultaneous permutation projector on the actual Stacks
compact-support Frobenius, with both character operations performed on the
same source scheme and compactification. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients EtaleLinearHom BettiPhaseGraph
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable {k F Ω A : Type} [Field k] [Fintype k] [Field F] [Fintype F] [Field Ω] [Algebra F Ω]
    [CommRing A] [Nontrivial A] [Algebra k A]
    (f : Spec (.of A) ⟶ Spec (.of F)) (J : CompactificationOf (Over.mk f)) (i : ℤ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λ" => Integral k
local notation "X" => Spec (.of A)
local notation "lift" => sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ))
local notation "H" => compactSupportSheafCohomology (Λ) f J Ω i
local notation "L" => stacksCharacterLimit ι ψ

def stacksTowerRealization : (ℕᵒᵖ ⥤ ModSheaf (X) (Λ)) ⥤ ModuleCat.{1} Coeff :=
  (Functor.whiskeringRight ℕᵒᵖ _ _).obj ((lift) ⋙ (H)) ⋙ (L)
local notation "E" => stacksTowerRealization (Ω := Ω) f J i ι ψ

instance : (E).Additive := by
  have := compactSupportSheafCohomology_additive (Λ) f J Ω i
  let limV : (ℕᵒᵖ ⥤ ModuleCat.{1} (Λ)) ⥤ ModuleCat.{1} (Λ) := lim
  have : PreservesBinaryBiproducts limV := preservesBinaryBiproducts_of_preservesBinaryProducts _
  have : limV.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let e := ModuleCat.extendScalars.{0,0,1} (specialize k ι ψ)
  have : e.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj _).isLeftAdjoint
  have : PreservesBinaryBiproducts e := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : e.Additive := Functor.additive_of_preservesBinaryBiproducts _
  change ((Functor.whiskeringRight ℕᵒᵖ _ _).obj ((lift) ⋙ (H)) ⋙ limV ⋙ e).Additive
  infer_instance

variable (p a : ℕ) [Fact p.Prime] [CharP F p] (card : Fintype.card F = p^a)
local notation "Fr" => compactSupportSheafFrobenius (Λ) f J Ω p a card i
def stacksTowerFrobenius : (E) ⟶ (E) :=
  Functor.whiskerRight ((Functor.whiskeringRight ℕᵒᵖ _ _).map (Functor.whiskerLeft (lift) (Fr))) (L)
local notation "w" => stacksTowerFrobenius (Ω := Ω) f J i ι ψ p a card
variable (r u : A) (et : Algebra.Etale A (KummerSign.Cover u)) (odd : ringChar k ≠ 2)
local notation "D" => signedTower (k := k) r u et
local notation "T" => universalPermutationTower (k := k) r ⋙ tensorCoefficientRight (KummerSign.permutationSheaf u et (Λ))
local notation "s" => jointPermutationRetract r u et odd (E)

theorem stacksJointPermutationFrobenius_charpoly [Module.Finite Coeff ((E).obj (D))] [Module.Finite Coeff ((E).obj (T))] :
    (((w).app (D)).hom).charpoly = (((w).app (T)).hom.restrict
      (retractFrobenius_stable (s) _ _ (jointPermutationRetract_frobenius r u et odd (E) (w)))).charpoly :=
  jointPermutationFrobenius_charpoly r u et odd (E) (w)

end DimensionGrowth.Deligne
