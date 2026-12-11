/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactTensorCoordinates
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneTensorAverageFactors

/-! On a common compactification the arithmetic signed average and the
split character projector have the same image rank in every degree. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace DimensionGrowth.Deligne
open BettiPhaseGraph ArtinSchreierTwist EtaleLinearHom EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] Sheaf.monoidalCategory

private theorem normalized_comp {K : Type} [Field K] {V W : ModuleCat.{1} K}
    (v : V ⟶ W) (a d : V ⟶ V) (p t : W ⟶ W) (q : K) (nz : q ≠ 0)
    (add : a ≫ v = v ≫ (q • p)) (quad : d ≫ v = v ≫ t) :
    ((q*2)⁻¹ • (a ≫ (𝟙 V - d))) ≫ v = v ≫ p ≫ ((2 : K)⁻¹ • (𝟙 W - t)) := by
  have h : (𝟙 V - d) ≫ v = v ≫ (𝟙 W - t) := by
    rw [Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp,Category.comp_id,quad]
  rw [Linear.smul_comp,Category.assoc,h,← Category.assoc a,add,Linear.comp_smul,Linear.smul_comp,
    smul_smul,Category.assoc,Linear.comp_smul,Linear.comp_smul]
  congr 1
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ nz, mul_one]

variable {k A Ω : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] [Field Ω] [Algebra Ω A]
    (r s : A) (unit : IsUnit s) (two : IsUnit (2 : A)) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (C : TauCeti.Compactification (Spec.algebraMap Ω A)) (n : ℕ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "T" => positiveOrderQuotients ι ψ
local notation "X" => Spec (.of A)
local notation "et₁" => (finiteEtale_fibre k A r).1
local notation "et₂" => (KummerSign.cover_finiteEtale s unit two).1
local notation "U" => siteObject k r (et₁)
local notation "L" => (T) ⋙ permutationValueSheaf (Λ := (O)) (U)
local notation "D" => orderPermutationDiagram ι ψ k r
local notation "K" => KummerSign.permutationSheaf s (et₂) (O)
local notation "d" => (freeSections (O) (X) ⋙ presheafToSheaf (X).smallEtaleTopology (ModuleCat.{0} (O))).map (KummerSign.deck s (et₂))
local notation "q" => orderToCharacterField ι ψ
local notation "θ" => integralTraceCharacter ι ψ k
local notation "H" => orderCompactRealization ι ψ C n
local notation "Aop" a:arg => Functor.whiskerRight (Functor.whiskerLeft (T)
  (permutationValueDeck (Λ := (O)) (U) (siteDeck k r (et₁) a))) (tensorRight (K))
local notation "Qop" => Functor.whiskerLeft (L) ((curriedTensor (ModSheaf (X) (O))).flip.map (d))
local notation "B" => (H).obj ((L) ⋙ tensorRight (K))
local notation "G" => (H).obj ((D) ⋙ tensorCoefficientRight (K))
local notation "joint" => orderCompactSignedCharacterRetract ι ψ k r odd C n s (et₂)
local notation "ap" => orderCharacterTowerRetract ι ψ k r odd

/-- Equality of the two actual image dimensions on a single compactification;
the square root parameter may be any unit. -/
theorem tensorRank_eq_jointProjector :
    Module.finrank (Kχ) (LinearMap.range (orderTensorProjector r s unit two ι ψ (EndpointOrthogonality.stacksCompactification C) n)) =
      Module.finrank (Kχ) (LinearMap.range ((joint).r ≫ (joint).i).hom) := by
  let e := compactTensorCoordinates r ι ψ C n (K)
  let a : (B) ⟶ (B) := ∑ x : k, (q) (θ x) • (H).map (Aop x)
  let c : (B) ⟶ (B) := (H).map (Qop)
  let p : (G) ⟶ (G) := (H).map (Functor.whiskerRight ((ap).r ≫ (ap).i) (tensorCoefficientRight (K)))
  let t : (G) ⟶ (G) := (H).map ((KummerSign.tensorDiagram (D)).map (d))
  let count : Kχ := Fintype.card k
  have card : (Fintype.card (PhaseDeck k) : Kχ) = count * 2 := by
    rw [Fintype.card_congr (phaseDeckCoordinates k),Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  have arith : tensorRealizationAverage r s unit two ι ψ C n =
      (((count*2)⁻¹ • (a ≫ (𝟙 (B) - c))).hom) := by
    rw [orderTensorProjector_factors,card,ModuleCat.hom_smul,ModuleCat.hom_comp,ModuleCat.hom_sub,ModuleCat.hom_id]
    unfold a
    simp only [ModuleCat.hom_sum,ModuleCat.hom_smul]
    rfl
  have add : a ≫ e.hom = e.hom ≫ (count • p) := compactTensorCoordinates_additive r ι ψ C n (K) odd
  have quad : c ≫ e.hom = e.hom ≫ t := compactTensorCoordinates_second r ι ψ C n (K) (d)
  have normalized := normalized_comp e.hom a c p t count (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) add quad
  have geom : (joint).r ≫ (joint).i = p ≫ ((2 : Kχ)⁻¹ • (𝟙 (G) - t)) :=
    compactJointProjector_factors ι ψ k r odd C n s (et₂)
  rw [← tensorRealizationAverage_eq,arith,geom]
  apply projectorRank_eq_of_intertwining (F := Kχ) (V := (B)) (W := (G)) e.toLinearEquiv
  exact ConcreteCategory.congr_hom normalized

end DimensionGrowth.Deligne
