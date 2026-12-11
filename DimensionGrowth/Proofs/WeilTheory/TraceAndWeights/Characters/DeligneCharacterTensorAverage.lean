/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneIntegralTranslationAverage
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactRealizationScalars
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneTensorCoefficientNaturality

/-! The compact additive character projector equals its normalized average
of sheet translations with an arbitrary fixed tensor coefficient. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EtaleLinearHom ArtinSchreierTwist EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
section Tensor
variable {X : Scheme.{0}} {R : Type} [CommRing R] (G : ModSheaf X R)

theorem tensorCoefficientRight_linear : (tensorCoefficientRight G).Linear R := by
  constructor
  intro M N m a
  let sh := presheafToSheaf X.smallEtaleTopology (ModuleCat.{0} R)
  change sh.map ((a • m).hom ▷ G.obj) = a • sh.map (m.hom ▷ G.obj)
  rw [← sh.map_smul]
  apply sh.congr_map
  apply NatTrans.ext
  funext U
  exact MonoidalLinear.smul_whiskerRight a (m.hom.app U) (G.obj.obj U)
end Tensor
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] {A : Type} [CommRing A] [Nontrivial A] [Algebra L A]
    (r : A) (odd : ringChar k ≠ 2) {F : Type} [Field F] {f : Spec (.of A) ⟶ Spec (.of F)}
    (C : TauCeti.Compactification f) (i : ℕ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "S" => ModSheaf (Spec (.of A)) (O)
local notation "h" => orderCompactRealization ι ψ C i
local notation "q" => orderToCharacterField ι ψ
local notation "D" => orderPermutationDiagram ι ψ L r
local notation "p" => orderCharacterTowerRetract ι ψ L r odd
local notation "θ" => integralTraceCharacter ι ψ L
local notation "T" => positiveOrderQuotients ι ψ
local notation "et" => (finiteEtale_fibre L A r).1
local notation "V" => siteObject L r (et)
local notation "val" => (T) ⋙ permutationValueSheaf (Λ := (O)) (V)
local notation "τ" z:arg => Functor.whiskerLeft (T) (permutationValueDeck (Λ := (O)) (V) (siteDeck L r (et) z))
variable (coeffSheaf : ModSheaf (Spec (.of A)) ↥(characterOrder ι ψ))
local notation "tw" => tensorCoefficientRight coeffSheaf
local notation "w" => (Functor.whiskeringRight ℕᵒᵖ (S) (S)).obj (tw)
local notation "e" => positivePermutationValuesIso ι ψ L r

/-- Cofinal shift with its original maps on modules of coefficients. -/
@[no_expose] def positiveTwistedCompactIso :
    (h).obj ((val) ⋙ (tw)) ≅ (h).obj ((D) ⋙ (tw)) :=
  (h).mapIso (Functor.isoWhiskerRight (e) (tw)) ≪≫
    (orderCompactReindexIso ι ψ C i positivePrecision).app ((D) ⋙ (tw))

theorem compactTranslationAverage_intertwines :
    (∑ z : L, (q) (θ z) • (h).map ((w).map (τ z))) ≫ (positiveTwistedCompactIso ι ψ L r C i coeffSheaf).hom =
      (positiveTwistedCompactIso ι ψ L r C i coeffSheaf).hom ≫
        ((Fintype.card L : Kχ) • (h).map ((w).map ((p).r ≫ (p).i))) := by
  let := compactRealization_additive ι ψ C i
  let := tensorCoefficientRight_linear coeffSheaf
  let wF := w
  have lin : wF.Linear (O) := ⟨fun m a ↦ NatTrans.ext (funext fun v ↦ (tw).map_smul a (m.app v))⟩
  let p₀ := (p).r ≫ (p).i
  let v := (w).map (e).hom
  let d := Functor.whiskerLeft positivePrecision p₀
  let b := (orderCompactReindexIso ι ψ C i positivePrecision).hom.app ((D) ⋙ (tw))
  have square := ((wF ⋙ (h)).congr_map (positiveTranslationAverage_intertwines ι ψ L r odd))
  change (h).map (wF.map (_ ≫ _)) = (h).map (wF.map (_ ≫ _)) at square
  simp only [wF.map_comp,(h).map_comp,wF.map_sum,wF.map_smul,(h).map_sum,compactRealization_map_smul,map_natCast] at square
  have nat := (orderCompactReindexIso ι ψ C i positivePrecision).hom.naturality (wF.map p₀)
  have move : (h).map (wF.map d) ≫ b = b ≫ (h).map (wF.map p₀) := nat
  change _ ≫ (h).map v ≫ b = ((h).map v ≫ b) ≫ _
  rw [← Category.assoc,square,Category.assoc,Linear.smul_comp,move,← Linear.comp_smul,Category.assoc]
omit [Algebra k L] in
/-- The same comparison commutes with maps on the fixed tensor factor,
in particular with the quadratic involution. -/
theorem positiveTwistedCompactIso_second {G₁ G₂ : ModSheaf (Spec (.of A)) ↥(characterOrder ι ψ)} (b : G₁ ⟶ G₂) :
    (h).map ((KummerSign.tensorDiagram (val)).map b) ≫ (positiveTwistedCompactIso ι ψ L r C i G₂).hom =
      (positiveTwistedCompactIso ι ψ L r C i G₁).hom ≫ (h).map ((KummerSign.tensorDiagram (D)).map b) := by
  let v₁ := Functor.whiskerRight (e).hom (tensorCoefficientRight G₁)
  let v₂ := Functor.whiskerRight (e).hom (tensorCoefficientRight G₂)
  let m := (KummerSign.tensorDiagram (D)).map b
  let a := (KummerSign.tensorDiagram (val)).map b
  let d := (KummerSign.tensorDiagram (positivePrecision ⋙ (D))).map b
  let u₁ := (orderCompactReindexIso ι ψ C i positivePrecision).hom.app ((D) ⋙ tensorCoefficientRight G₁)
  let u₂ := (orderCompactReindexIso ι ψ C i positivePrecision).hom.app ((D) ⋙ tensorCoefficientRight G₂)
  have exchange : a ≫ v₂ = v₁ ≫ d := tensorDiagram_exchange (e).hom b
  have n : (h).map d ≫ u₂ = u₁ ≫ (h).map m :=
    (orderCompactReindexIso ι ψ C i positivePrecision).hom.naturality m
  change (h).map a ≫ (h).map v₂ ≫ u₂ = ((h).map v₁ ≫ u₁) ≫ (h).map m
  rw [← Category.assoc,← (h).map_comp,exchange,(h).map_comp,Category.assoc,n,Category.assoc]

end DimensionGrowth.Deligne
