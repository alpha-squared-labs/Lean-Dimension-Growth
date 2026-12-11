/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneOrderPermutationTower
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSimultaneousValueTensor
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneOrderPermutationTower

/-! Factor the joint geometric projector into the additive projector on
the full quadratic permutation sheaf and the half-difference of the
involution. This uses both naturalities of tensor product. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace DimensionGrowth.Deligne
open BettiPhaseGraph ArtinSchreierTwist EtaleLinearHom EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] Sheaf.monoidalCategory
section Tensor
variable {X : Scheme.{0}} {R : Type} [CommRing R]
local notation "S" => ModSheaf X R
local notation "sh" => presheafToSheaf X.smallEtaleTopology (ModuleCat.{0} R)

/-- Changing the second factor commutes with every map of towers in the first factor. -/
theorem tensorDiagram_exchange {D G : ℕᵒᵖ ⥤ S} (u : D ⟶ G) {K L : S} (b : K ⟶ L) :
    (KummerSign.tensorDiagram D).map b ≫ Functor.whiskerRight u (tensorCoefficientRight L) =
    Functor.whiskerRight u (tensorCoefficientRight K) ≫ (KummerSign.tensorDiagram G).map b := by
  apply NatTrans.ext
  funext m
  change (sh).map ((D.obj m).obj ◁ b.hom) ≫ (sh).map ((u.app m).hom ▷ L.obj) =
    (sh).map ((u.app m).hom ▷ K.obj) ≫ (sh).map ((G.obj m).obj ◁ b.hom)
  rw [← (sh).map_comp,← (sh).map_comp]
  exact (sh).congr_map (whisker_exchange (u.app m).hom b.hom)

end Tensor
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] {A : Type} [CommRing A] [Nontrivial A] [Algebra L A]
    (r : A) (odd : ringChar k ≠ 2) {F : Type} [Field F] {f : Spec (.of A) ⟶ Spec (.of F)}
    (j : TauCeti.Compactification f) (i : ℕ) (u : A) (et : Algebra.Etale A (KummerSign.Cover u))
local notation "O" => ↥(characterOrder ι ψ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "h" => orderCompactRealization ι ψ j i
local notation "D" => orderPermutationDiagram ι ψ L r
local notation "re" => orderCharacterTowerRetract ι ψ L r odd
local notation "P" => (re).r ≫ (re).i
local notation "K" => KummerSign.permutationSheaf u et (O)
local notation "S" => KummerSign.signSheaf u et (O)
local notation "z" => (presheafToSheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} (O))).map
  ((freeSections (O) (Spec (.of A))).map (KummerSign.deck u et))
local notation "joint" => orderCompactSignedCharacterRetract ι ψ L r odd j i u et

/-- The geometric character projector on compact cohomology is the product
of the integral additive projection and the quadratic sign projection. -/
theorem compactJointProjector_factors :
    (joint).r ≫ (joint).i =
      (h).map (Functor.whiskerRight (P) (tensorCoefficientRight (K))) ≫
        ((2 : Kχ)⁻¹ • (𝟙 _ - (h).map ((KummerSign.tensorDiagram (D)).map (z)))) := by
  let wT := KummerSign.tensorDiagram (D)
  let b := KummerSign.transfer u et (O)
  let qr := orderCompactSignRetract ι ψ j i u et (D)
  let p := P
  let a := Functor.whiskerRight p (tensorCoefficientRight (S))
  let c := Functor.whiskerRight p (tensorCoefficientRight (K))
  have exchange : qr.r ≫ (h).map a = (h).map c ≫ qr.r := by
    change ((2 : Kχ)⁻¹ • (h).map (wT.map b)) ≫ (h).map a = (h).map c ≫ ((2 : Kχ)⁻¹ • (h).map (wT.map b))
    rw [Linear.smul_comp,Linear.comp_smul,← (h).map_comp,← (h).map_comp]
    exact congrArg ((2 : Kχ)⁻¹ • ·) ((h).congr_map (tensorDiagram_exchange p b))
  let ar := orderCompactCharacterRetract ι ψ L r odd j i (tensorCoefficientRight (S))
  have add : ar.r ≫ ar.i = (h).map a := by
    change (h).map (Functor.whiskerRight (re).r _) ≫ (h).map (Functor.whiskerRight (re).i _) = _
    rw [← (h).map_comp]
    exact (h).congr_map (Functor.whiskerRight_comp _ _ _).symm
  change (qr.r ≫ ar.r) ≫ ar.i ≫ qr.i = (h).map c ≫ _
  rw [Category.assoc,← Category.assoc ar.r,add,← Category.assoc,exchange,Category.assoc]
  exact congrArg ((h).map c ≫ ·) (orderCompactSign_projector ι ψ j i u et (D))
end DimensionGrowth.Deligne
