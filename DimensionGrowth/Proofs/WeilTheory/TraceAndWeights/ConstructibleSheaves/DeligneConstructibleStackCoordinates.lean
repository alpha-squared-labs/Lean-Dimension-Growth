/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleCoverLimit
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneUnitChartCoordinates
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneDeckCompactificationTransport

/-! A single complex change of coordinates intertwines the Stacks
Frobenius and every arithmetic deck element, for any compactification. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier BettiPhaseGraph EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

section Scalars
variable (ι : Coeff →+* ℂ) {U V : ModuleCat.{1} ℚ_[2]} {W : ModuleCat.{1} Coeff}
local notation "j₀" => algebraMap ℚ_[2] Coeff
local notation "j₁" => ModuleCat.extendScalars.{0,0,1} (j₀)
local notation "j₂" => ModuleCat.extendScalars.{0,0,1} ι
local notation "j₃" => ModuleCat.extendScalars.{0,0,1} (ι.comp (j₀))
variable (c : (j₁).obj U ≅ W) (b : U ≅ V)
def coverComplexCoordinates : (j₂).obj W ≅ (j₃).obj V :=
  (j₂).mapIso c.symm ≪≫ ((ModuleCat.extendScalarsComp (j₀) ι).app U).symm ≪≫ (j₃).mapIso b

private theorem inverse_square {C : Type*} [Category* C] {U V : C} (b : U ≅ V) {u : U ⟶ U} {v : V ⟶ V}
    (h : u ≫ b.hom = b.hom ≫ v) : v ≫ b.inv = b.inv ≫ u := by
  apply (cancel_epi b.hom).mp
  rw [← Category.assoc,← h,Category.assoc,Iso.hom_inv_id,Category.comp_id,Iso.hom_inv_id_assoc]
private theorem paste {C : Type*} [Category* C] {U V W : C} {a : U ⟶ U} {b : V ⟶ V} {c : W ⟶ W}
    {u : U ⟶ V} {v : V ⟶ W} (h : a ≫ u = u ≫ b) (j : b ≫ v = v ≫ c) : a ≫ u ≫ v = (u ≫ v) ≫ c := by
  rw [← Category.assoc,h,Category.assoc,j,Category.assoc]
private theorem lift_square {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) {U V : C} {u : U ⟶ U} {v : V ⟶ V}
    {m : U ⟶ V} (h : u ≫ m = m ≫ v) : G.map u ≫ G.map m = G.map m ≫ G.map v :=
  (G.map_comp _ _).symm.trans ((G.congr_map h).trans (G.map_comp _ _))

theorem coverComplexCoordinates_natural (u : U ⟶ U) (v : V ⟶ V) (w : W ⟶ W)
    (hu : (j₁).map u ≫ c.hom = c.hom ≫ w) (hv : u ≫ b.hom = b.hom ≫ v) :
    (j₂).map w ≫ (coverComplexCoordinates ι c b).hom = (coverComplexCoordinates ι c b).hom ≫ (j₃).map v :=
  paste (lift_square (j₂) (inverse_square c hu)) (paste ((ModuleCat.extendScalarsComp (j₀) ι).inv.naturality u) (lift_square (j₃) hv))
end Scalars

variable {k F A Ω : Type} [Field k] [Fintype k] [Field F] [Fintype F] [Algebra k F] [NeZero (2:F)]
    [CommRing A] [Nontrivial A] [Algebra k A] [Algebra F A] [Algebra.FiniteType F A]
    (r s : A) (unit : IsUnit s) (two : IsUnit (2:A)) (J : CompactificationOf (Over.mk (Spec.algebraMap F A)))
    (p a : ℕ) [Fact p.Prime] [CharP F p] (q : Fintype.card F=p^a) (hp : 2 ≠ p)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) [Field Ω] [Algebra F Ω] [closure : IsAlgClosure F Ω]
local notation "Ω₀" => Ω
local notation "J₀" => (unitDeckCover_arithmeticModels k F r s unit).choose
local notation "emb" => ι.comp (algebraMap ℚ_[2] Coeff)
local notation "D" => affineUnitDeckOperators k F r s unit p a q hp (emb)
local notation "f" => Spec.algebraMap F A
local notation "H" => stacksTowerRealization (Ω := Ω₀) (f) J (i : ℤ) ι ψ
local notation "w" => stacksTowerFrobenius (Ω := Ω₀) (f) J (i : ℤ) ι ψ p a q
local notation "quad" => KummerSign.permutationSheaf s (KummerSign.cover_finiteEtale s unit two).1 (Integral k)
local notation "P" => universalPermutationTower (k := k) r ⋙ tensorCoefficientRight (quad)
local notation "deck" g:arg => universalJointDeck r s unit two g
local notation "ext₁" => ModuleCat.extendScalars.{0,0,1} ι
local notation "act" j:arg g:arg => (arithmeticDeckRationalAction r s j (Ω₀) 2 (i:ℤ) g).asHom
local notation "fr" j:arg => (rationalLim.{1} (ℓ := 2)).map (arithmeticDeckTowerFrobenius (k := k) r s j (Ω₀) 2 (i:ℤ) p a q)

include closure in
theorem affineStacksDeck_coordinates :
    ∃ e : (ext₁).obj ((H).obj (P)) ≃ₗ[ℂ] (Fin ((D).dimension i) → ℂ),
      (∀ g x, e ((ext₁).map ((H).map (deck g)) x) = (D).action i g (e x)) ∧
      ∀ x, e ((ext₁).map ((w).app (P)) x) = (D).frobenius i (e x) := by
  let : LocallyOfFiniteType (f) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  let b := deckCompactificationRationalIso (k := k) r s J (J₀) (Ω₀) 2 (i : ℤ)
  let c := universalCoverFrobeniusIso (Ω := Ω₀) ι ψ r s unit two (f) J (i : ℤ)
  let j := coverComplexCoordinates ι c b
  obtain ⟨e,deckEq,frEq⟩ := affineUnitDeckOperators_coordinates k F r s unit p a q hp (emb) (IsAlgClosure.equiv F (Alg F) Ω) i
  refine ⟨j.toLinearEquiv.trans e,?_,?_⟩
  · intro g x
    have h := coverComplexCoordinates_natural ι c b (act J g) (act (J₀) g) ((H).map (deck g))
      (universalCoverFrobeniusIso_deck (Ω := Ω₀) ι ψ r s unit two (f) J (i : ℤ) g)
      (deckCompactificationRationalIso_deck r s J (J₀) (Ω₀) 2 (i : ℤ) g)
    exact (congrArg e (ConcreteCategory.congr_hom h x)).trans (deckEq g (j.hom x))
  · intro x
    have h := coverComplexCoordinates_natural ι c b (fr J) (fr (J₀)) ((w).app (P))
      (universalCoverFrobeniusIso_commutes (Ω := Ω₀) ι ψ r s unit two (f) J (i : ℤ) p a q)
      (deckCompactificationRationalIso_frobenius (k := k) r s J (J₀) (Ω₀) 2 (i : ℤ) p a q)
    exact (congrArg e (ConcreteCategory.congr_hom h x)).trans (frEq (j.hom x))

end DimensionGrowth.Deligne
