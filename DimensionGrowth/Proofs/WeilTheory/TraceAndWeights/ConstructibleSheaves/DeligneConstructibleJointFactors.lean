/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleStackScalars

/-! The arithmetic joint projector factors on the actual compact group
as the additive projector times the quadratic half-difference. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier BettiPhaseGraph EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] (r u : A)
    (et : Algebra.Etale A (KummerSign.Cover u)) (odd : ringChar k ≠ 2)
    (H : (ℕᵒᵖ ⥤ ModSheaf (Spec (.of A)) (Integral k)) ⥤ ModuleCat.{1} Coeff) [H.Additive]
local notation "X" => Spec (.of A)
local notation "Λ₀" => Integral k
local notation "D" => universalPermutationTower (k := k) r
local notation "sg" => KummerSign.signSheaf u et (Λ₀)
local notation "quad" => KummerSign.permutationSheaf u et (Λ₀)
local notation "t" => KummerSign.tensorDiagram (D)
local notation "pr" => universalCharacterTowerRetract (k := k) r odd
local notation "sh" => presheafToSheaf (X).smallEtaleTopology (ModuleCat.{0} (Λ₀))
local notation "z" => (sh).map ((freeSections (Λ₀) (X)).map (KummerSign.deck u et))
local notation "sr" => jointPermutationRetract r u et odd H

theorem jointPermutationRetract_factors :
    (sr).r ≫ (sr).i = H.map (Functor.whiskerRight ((pr).r ≫ (pr).i) (tensorCoefficientRight (quad))) ≫
      ((2:Coeff)⁻¹ • (𝟙 _ - H.map ((t).map (z)))) := by
  let v := KummerSign.transfer u et (Λ₀)
  let w := KummerSign.inclusion u et (Λ₀)
  let b := (pr).r ≫ (pr).i
  let pr₁ := Functor.whiskerRight b (tensorCoefficientRight (sg))
  let pr₂ := Functor.whiskerRight b (tensorCoefficientRight (quad))
  let t₁ := (2:Coeff)⁻¹ • H.map ((t).map v)
  have exchange : t₁ ≫ H.map pr₁ = H.map pr₂ ≫ t₁ := by
    change ((2:Coeff)⁻¹ • _) ≫ _ = _ ≫ ((2:Coeff)⁻¹ • _)
    rw [Linear.smul_comp,Linear.comp_smul,← H.map_comp,← H.map_comp]
    exact congrArg ((2:Coeff)⁻¹ • ·) (H.congr_map (tensorDiagram_exchange b v))
  have add : H.map (Functor.whiskerRight (pr).r (tensorCoefficientRight (sg))) ≫
      H.map (Functor.whiskerRight (pr).i (tensorCoefficientRight (sg))) = H.map pr₁ := by
    rw [← H.map_comp]
    exact H.congr_map (Functor.whiskerRight_comp _ _ _).symm
  have quadEq : v ≫ w = 𝟙 _ - z := by
    change (sh).map (factorThruImage _) ≫ (sh).map (image.ι _) = _
    rw [← (sh).map_comp,image.fac]
    change (sh).map (𝟙 _-_) = _
    rw [(sh).map_sub,(sh).map_id]
  have Tadd : ((t) ⋙ H).Additive := inferInstance
  have sub : t₁ ≫ H.map ((t).map w) = (2:Coeff)⁻¹ • (𝟙 _ - H.map ((t).map (z))) := by
    change ((2:Coeff)⁻¹ • ((t) ⋙ H).map v) ≫ ((t) ⋙ H).map w = _
    rw [Linear.smul_comp,← Functor.map_comp,quadEq,Functor.map_sub,((t) ⋙ H).map_id]
    rfl
  change (t₁ ≫ H.map (Functor.whiskerRight (pr).r (tensorCoefficientRight (sg)))) ≫
    H.map (Functor.whiskerRight (pr).i (tensorCoefficientRight (sg))) ≫ H.map ((t).map w) = _
  rw [Category.assoc,← Category.assoc (H.map (Functor.whiskerRight (pr).r _)),add,← Category.assoc,exchange,Category.assoc,sub]

end DimensionGrowth.Deligne
