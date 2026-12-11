/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticDeckCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleAdicSpecialization
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupportFunctoriality

/-! The deck operators commute with reduction of the coefficient functions.
They act on the same inverse limit of compact groups and its rationalization. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Locally constant coefficient functions, covariantly in their values. -/
def locallyConstantCoefficient (Λ : Type) [CommRing Λ] (Y : Scheme.{0}) :
    ModuleCat.{1} Λ ⥤ EtaleModules.{0,0} Λ Y where
  obj M := smallEtaleLocallyConstantMapsModuleSheaf.{0,0} Λ Y M
  map {M N} f := {
    hom := {
      app := fun _ ↦ ModuleCat.ofHom (LocallyConstant.mapₗ Λ f.hom)
      naturality := fun _ _ _ ↦ rfl } }

variable {k : Type} [Field k] [Fintype k] {R : Type} [CommRing R] [Algebra k R] (r s : R)
    {E : Type} [Field E] [Fintype E] [Algebra E R]
    (j : CompactificationOf (Over.mk (Spec.algebraMap E R))) (Ω : Type) [Field Ω] [Algebra E Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ)
local notation "Λ" => ℤ_[ℓ]
local notation "π" => Spec.algebraMap R (deckPairRing k r s)
local notation "T" => EtaleSpecialization.coefficientTower ℓ ⋙ ModuleCat.uliftFunctor.{1,0} (Λ)
local notation "D" => locallyConstantCoefficient (Λ) (Spec (.of (deckPairRing k r s))) ⋙ etaleModuleDirectImage.{0,0} (Λ) (π)
local notation "S₀" => Stacks.DerivedIndexing.singlePlusFunctor (EtaleModules.{0,0} (Λ) (Spec (.of R))) 0
local notation "C₀" => compactSupportFrobeniusFunctor.{0,0} (Λ) (Spec.algebraMap E R) j Ω
local notation "H₀" => DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (Λ)) i
local notation "U" => (T) ⋙ (D) ⋙ (S₀) ⋙ (C₀) ⋙ (H₀)
local notation "Q₀" => ModuleCat.extendScalars.{0,0,1} (algebraMap (Λ) ℚ_[ℓ])

/-- The automorphisms at successive dyadic or ℓ-primary precisions use
the same pullback of functions on each étale neighbourhood. -/
def arithmeticDeckTowerAction : PhaseDeck k →* End (U) where
  toFun t := .of {
    app := fun a ↦ (arithmeticDeckCompactAction r s (Λ) ((T).obj a) j Ω i t).asHom
    naturality := by
      intro a b f
      let A := arithmeticDeckSheafAction r s (Λ) ((T).obj a) t
      let B := arithmeticDeckSheafAction r s (Λ) ((T).obj b) t
      let red := (D).map ((T).map f)
      have eq : red ≫ B.asHom = A.asHom ≫ red := by
        apply Sheaf.hom_ext
        apply NatTrans.ext
        funext V
        rfl
      exact (((S₀) ⋙ (C₀) ⋙ (H₀)).map_comp _ _).symm.trans
        ((congrArg ((S₀) ⋙ (C₀) ⋙ (H₀)).map eq).trans (((S₀) ⋙ (C₀) ⋙ (H₀)).map_comp _ _)) }
  map_one' := by
    apply End.ext
    apply NatTrans.ext
    funext a
    exact congrArg End.asHom (map_one (arithmeticDeckCompactAction r s (Λ) ((T).obj a) j Ω i))
  map_mul' t u := by
    apply End.ext
    apply NatTrans.ext
    funext a
    exact congrArg End.asHom (map_mul (arithmeticDeckCompactAction r s (Λ) ((T).obj a) j Ω i) t u)

def arithmeticDeckRationalAction : PhaseDeck k →* End ((Q₀).obj (limit (U))) :=
  ((Q₀).mapEnd _).comp ((lim.mapEnd (U)).comp (arithmeticDeckTowerAction r s j Ω ℓ i))

variable (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e)
local notation "θ" => canonicalCompactSupportFrobeniusNatTrans.{0,0} (Λ) (Spec.algebraMap E R) j Ω p e card

def arithmeticDeckTowerFrobenius : U ⟶ U :=
  Functor.whiskerLeft (T) (Functor.whiskerLeft (D) (Functor.whiskerLeft (S₀) (Functor.whiskerRight (θ) (H₀))))

/-- On rational compact cohomology, geometric Frobenius commutes with
every element of the deck group. -/
theorem arithmeticDeckRationalAction_commutes (t : PhaseDeck k) :
    let F := (Q₀).map (lim.map (arithmeticDeckTowerFrobenius (k := k) r s j Ω ℓ i p e card))
    (arithmeticDeckRationalAction r s j Ω ℓ i t).asHom ≫ F =
      F ≫ (arithmeticDeckRationalAction r s j Ω ℓ i t).asHom := by
  let A := (arithmeticDeckTowerAction r s j Ω ℓ i t).asHom
  let F := arithmeticDeckTowerFrobenius (k := k) r s j Ω ℓ i p e card
  have eq : A ≫ F = F ≫ A := by
    apply NatTrans.ext
    funext a
    exact arithmeticDeckCompactAction_commutes r s (Λ) ((T).obj a) j Ω i p e card t
  let linear := (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} (Λ)) ⥤ _) ⋙ (Q₀)
  exact (linear.map_comp A F).symm.trans ((congrArg linear.map eq).trans (linear.map_comp F A))

end DimensionGrowth.Deligne
