/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleStackScalars
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleSheetDeck

/-! The additive and quadratic deck actions transport separately under
the same coordinate isomorphism of the arithmetic compact groups. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] Sheaf.monoidalCategory
variable {k A F Ω : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] (r s : A)
    (unit : IsUnit s) (two : IsUnit (2:A)) [Field F] [Field Ω] [Algebra F Ω]
    (f : Spec (.of A) ⟶ Spec (.of F)) (J : CompactificationOf (Over.mk f)) (d : ℤ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λ₀" => Integral k
local notation "T" => EndpointOrthogonality.regularCoefficientDiagram k
local notation "et" => (finiteEtale_fibre k A r).1
local notation "U" => siteObject k r (et)
local notation "U₀" => (T) ⋙ permutationValueSheaf (Λ := Λ₀) (U)
local notation "D" => universalPermutationTower (k := k) r
local notation "quad" => KummerSign.permutationSheaf s (KummerSign.cover_finiteEtale s unit two).1 (Λ₀)
local notation "e₀" => Functor.isoWhiskerLeft (U₀) (coefficientTensorSheafIso (quad)).symm
local notation "e₁" => Functor.isoWhiskerRight (universalPermutationValuesIso (k := k) r) (tensorCoefficientRight (quad))
local notation "H" => stacksTowerRealization (Ω := Ω) f J d ι ψ
local notation "τ" a:arg => Functor.whiskerLeft (T) (permutationValueDeck (Λ := Λ₀) (U) (siteDeck k r (et) a))
local notation "tw" => tensorCoefficientRight (quad)
local notation "right" => tensorRight (quad)
local notation "v" => (H).mapIso (universalTensorCoordinates (k := k) r s unit two)

theorem universalTensorCoordinates_additive (odd : ringChar k ≠ 2) :
    let p := universalCharacterTowerRetract (k := k) r odd
    (∑ a : k, twoAdicLift ι ψ a • (H).map (Functor.whiskerRight (τ a) (right))) ≫
      (v).hom = (v).hom ≫ ((Fintype.card k : Coeff) • (H).map (Functor.whiskerRight (p.r ≫ p.i) (tw))) := by
  let u := (H).map (e₀).hom
  have square (a : k) : (H).map (Functor.whiskerRight (τ a) (right)) ≫ u =
    u ≫ (H).map (Functor.whiskerRight (τ a) (tw)) := by
    rw [← (H).map_comp,← (H).map_comp]
    apply (H).congr_map
    exact NatTrans.ext (funext fun j ↦ (coefficientTensorSheafIso (quad)).inv.naturality ((τ a).app j))
  have w : (∑ a : k, twoAdicLift ι ψ a • (H).map (Functor.whiskerRight (τ a) (right))) ≫ u =
      u ≫ ∑ a : k, twoAdicLift ι ψ a • (H).map (Functor.whiskerRight (τ a) (tw)) := by
    simp only [Preadditive.sum_comp,Preadditive.comp_sum,Linear.comp_smul,Linear.smul_comp,square]
  change _ ≫ (H).map ((e₀).hom ≫ (e₁).hom) = (H).map ((e₀).hom ≫ (e₁).hom) ≫ _
  rw [(H).map_comp,← Category.assoc,w,Category.assoc,Category.assoc]
  exact congrArg (u ≫ ·) (stacksTranslationAverage_intertwines (Ω := Ω) f J d ι ψ r odd (quad))

theorem universalTensorCoordinates_second (b : (quad) ⟶ (quad)) :
    (H).map (Functor.whiskerLeft (U₀) ((curriedTensor _).flip.map b)) ≫ (v).hom =
      (v).hom ≫ (H).map ((KummerSign.tensorDiagram (D)).map b) := by
  let z := Functor.whiskerLeft (U₀) ((curriedTensor _).flip.map b)
  let m := (KummerSign.tensorDiagram (U₀)).map b
  have w : z ≫ (e₀).hom = (e₀).hom ≫ m := by
    apply NatTrans.ext
    funext i
    let P := (U₀).obj i
    let e := (coefficientTensorSheafIso (quad)).app P
    change (P ◁ b) ≫ e.inv = e.inv ≫ (tensorCoefficientMap b).app P
    have sq : (tensorCoefficientMap b).app P ≫ e.hom = e.hom ≫ (P ◁ b) := tensorCoefficientMap_comparison b P
    rw [← cancel_epi e.hom,e.hom_inv_id_assoc,← Category.assoc,← sq,Category.assoc,e.hom_inv_id,Category.comp_id]
  apply Eq.trans ((H).map_comp _ _).symm
  refine ((H).congr_map ?_).trans ((H).map_comp _ _)
  change z ≫ (e₀).hom ≫ (e₁).hom = ((e₀).hom ≫ (e₁).hom) ≫ _
  have ex : m ≫ (e₁).hom = (e₁).hom ≫ (KummerSign.tensorDiagram (D)).map b :=
    tensorDiagram_exchange (universalPermutationValuesIso (k := k) r).hom b
  rw [← Category.assoc,w,Category.assoc,ex,Category.assoc]

end DimensionGrowth.Deligne
