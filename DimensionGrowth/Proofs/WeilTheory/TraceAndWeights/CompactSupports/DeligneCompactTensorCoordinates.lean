/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneCharacterTensorAverage
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneTensorCoefficientNaturality

/-! Compare the normalized geometric projectors on the positive sheet
tower with those on the original compact permutation groups. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EtaleLinearHom ArtinSchreierTwist EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] Sheaf.monoidalCategory
variable {k A F : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] (r : A)
    [Field F] {f : Spec (.of A) ⟶ Spec (.of F)} (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (C : TauCeti.Compactification f) (n : ℕ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "T" => positiveOrderQuotients ι ψ
local notation "X" => Spec (.of A)
local notation "et" => (finiteEtale_fibre k A r).1
local notation "V" => siteObject k r (et)
local notation "D₊" => (T) ⋙ permutationValueSheaf (Λ := (O)) (V)
local notation "D" => orderPermutationDiagram ι ψ k r
local notation "H" => orderCompactRealization ι ψ C n
local notation "τ" a:arg => Functor.whiskerLeft (T) (permutationValueDeck (Λ := (O)) (V) (siteDeck k r (et) a))
local notation "q" => orderToCharacterField ι ψ
local notation "θ" => integralTraceCharacter ι ψ k
variable (coeffSheaf : ModSheaf (Spec (.of A)) ↥(characterOrder ι ψ))
local notation "e₀" => Functor.isoWhiskerLeft (D₊) (coefficientTensorSheafIso coeffSheaf).symm
local notation "e₁" => positiveTwistedCompactIso ι ψ k r C n coeffSheaf
local notation "tw" => tensorCoefficientRight coeffSheaf
local notation "s" => tensorRight coeffSheaf

@[no_expose] def compactTensorCoordinates :
    (H).obj ((D₊) ⋙ (s)) ≅ (H).obj ((D) ⋙ (tw)) :=
  (H).mapIso (e₀) ≪≫ (e₁)

theorem compactTensorCoordinates_additive (odd : ringChar k ≠ 2) :
    let p := orderCharacterTowerRetract ι ψ k r odd
    (∑ a : k, (q) (θ a) • (H).map (Functor.whiskerRight (τ a) (s))) ≫
      (compactTensorCoordinates r ι ψ C n coeffSheaf).hom =
      (compactTensorCoordinates r ι ψ C n coeffSheaf).hom ≫ ((Fintype.card k : Kχ) •
        (H).map (Functor.whiskerRight (p.r ≫ p.i) (tw))) := by
  let u := (H).map (e₀).hom
  have square (a : k) : (H).map (Functor.whiskerRight (τ a) (s)) ≫ u =
    u ≫ (H).map (Functor.whiskerRight (τ a) (tw)) := by
    rw [← (H).map_comp,← (H).map_comp]
    apply (H).congr_map
    exact NatTrans.ext (funext fun j ↦ (coefficientTensorSheafIso coeffSheaf).inv.naturality ((τ a).app j))
  have w : (∑ a : k, (q) (θ a) • (H).map (Functor.whiskerRight (τ a) (s))) ≫ u =
      u ≫ ∑ a : k, (q) (θ a) • (H).map (Functor.whiskerRight (τ a) (tw)) := by
    simp only [Preadditive.sum_comp,Preadditive.comp_sum,Linear.comp_smul,Linear.smul_comp,square]
  change _ ≫ u ≫ (e₁).hom = (u ≫ (e₁).hom) ≫ _
  rw [← Category.assoc,w,Category.assoc,Category.assoc]
  exact congrArg (u ≫ ·) (compactTranslationAverage_intertwines ι ψ k r odd C n coeffSheaf)

theorem compactTensorCoordinates_second (b : coeffSheaf ⟶ coeffSheaf) :
    (H).map (Functor.whiskerLeft (D₊) ((curriedTensor _).flip.map b)) ≫ (compactTensorCoordinates r ι ψ C n coeffSheaf).hom =
      (compactTensorCoordinates r ι ψ C n coeffSheaf).hom ≫ (H).map ((KummerSign.tensorDiagram (D)).map b) := by
  let z := Functor.whiskerLeft (D₊) ((curriedTensor _).flip.map b)
  let m := (KummerSign.tensorDiagram (D₊)).map b
  have w : z ≫ (e₀).hom = (e₀).hom ≫ m := by
    apply NatTrans.ext
    funext i
    let P := (D₊).obj i
    let e := (coefficientTensorSheafIso coeffSheaf).app P
    change (P ◁ b) ≫ e.inv = e.inv ≫ (tensorCoefficientMap b).app P
    have sq : (tensorCoefficientMap b).app P ≫ e.hom = e.hom ≫ (P ◁ b) := tensorCoefficientMap_comparison b P
    rw [← cancel_epi e.hom,e.hom_inv_id_assoc,← Category.assoc,← sq,Category.assoc,e.hom_inv_id,Category.comp_id]
  change (H).map z ≫ (H).map (e₀).hom ≫ (e₁).hom = ((H).map (e₀).hom ≫ (e₁).hom) ≫ _
  rw [← Category.assoc,← (H).map_comp,w,(H).map_comp,Category.assoc,positiveTwistedCompactIso_second,Category.assoc]
end DimensionGrowth.Deligne
