/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalCoverFrobenius
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneCoverFunctionTransfer
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ExtensionByZeroIntegralDirectImage

/-! Conjugation on the canonical Frobenius twists of two arithmetic
permutation sheaves when their geometric covers differ by translation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Frobenius Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (Λ : Type) [CommRing Λ] {E : Type} [Field E] [Fintype E]
    {U W Y : Over (Spec (.of E))} (i : U ⟶ Y) (j : W ⟶ Y) (Ω : Type) [Field Ω] [Algebra E Ω]
    (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e)
local notation "π" i:arg => fieldBaseChangeMap i Ω
local notation "Z" X:arg => fieldBaseChange X Ω
local notation "F" X:arg => geometricFrobeniusBaseChange X Ω p e card
local notation "pf" h:arg => etaleModuleDirectImage.{0,0} Λ h
local notation "proj" X:arg => fieldBaseChangeProj X Ω
local notation "β" i:arg => coverFunctionsBaseChange Λ (Over.Hom.left i) (π i) (proj _) (proj _) (isPullback_fieldBaseChangeMap i Ω)
local notation "η" i:arg M:arg => (frobeniusBaseChangeTwist.{0,0} Λ Y Ω p e card).app
  ((pf (Over.Hom.left i)).obj ((locallyConstantCoefficient Λ _).obj M))
local notation "Fr" X:arg i:arg => coverFunctionMap Λ (π i) ((π i) ≫ (F Y)) (F X)
  (geometricFrobeniusBaseChange_comp_fieldBaseChangeMap i p e card Ω) ≫ (coverFunctionDirectImageComp Λ (π i) (F Y)).hom
variable (c : fieldBaseChange W Ω ≅ fieldBaseChange U Ω) (hc : c.hom ≫ fieldBaseChangeMap i Ω = fieldBaseChangeMap j Ω)
  (d : fieldBaseChange U Ω ⟶ fieldBaseChange U Ω) (hd : d ≫ fieldBaseChangeMap i Ω = fieldBaseChangeMap i Ω)
local notation "u" => coverFunctionMap Λ (π i) (π j) c.hom hc
local notation "δ" => coverFunctionMap Λ (π i) (π i) d hd

private theorem geometricSquare (rel : (F W) ≫ c.hom = c.hom ≫ (F U) ≫ d) :
    (u) ≫ (Fr W j) = (δ) ≫ (Fr U i) ≫ Functor.whiskerRight (u) (pf (F Y)) := by
  let u' := coverFunctionMap Λ ((π i) ≫ (F Y)) ((π j) ≫ (F Y)) c.hom (by rw [← Category.assoc,hc])
  have eq : (u) ≫ coverFunctionMap Λ (π j) ((π j) ≫ (F Y)) (F W) (geometricFrobeniusBaseChange_comp_fieldBaseChangeMap j p e card Ω) =
      (δ) ≫ coverFunctionMap Λ (π i) ((π i) ≫ (F Y)) (F U) (geometricFrobeniusBaseChange_comp_fieldBaseChangeMap i p e card Ω) ≫ u' := by
    simp only [u',coverFunctionMap_comp]
    have heq (a b : Z W ⟶ Z U) (ha hb) (h : a = b) :
        coverFunctionMap Λ (π i) ((π j) ≫ (F Y)) a ha = coverFunctionMap Λ (π i) ((π j) ≫ (F Y)) b hb := by
      subst b
      rfl
    apply heq
    simpa only [Category.assoc] using rel
  have q := congrArg (· ≫ (coverFunctionDirectImageComp Λ (π j) (F Y)).hom) eq
  simp only [Category.assoc] at q
  rw [show u' ≫ _ = _ from coverFunctionMap_directImage Λ (π i) (π j) (F Y) c.hom hc] at q
  simpa only [Category.assoc] using q

variable [IsIntegralHom i.left] [IsIntegralHom j.left]
include c hc in
/-- A comparison on the actual pullbacks of the arithmetic direct images,
natural in the full coefficient module. -/
def permutationBaseChangeIso :=
  (β i) ≪≫ coverFunctionsIsoOver Λ (π i) (π j) c hc ≪≫ (β j).symm

private theorem arithmeticSquare (M : ModuleCat.{1} Λ) :
    ((β i).app M).hom ≫ (Fr U i).app M = (η i M) ≫ (pf (F Y)).map ((β i).app M).hom := by
  change _ ≫ ((coverFunctionMap Λ _ _ _ _).app M ≫ _) = _
  rw [coverFunctionMap_twistTransfer]
  exact coverFunctionsBaseChange_frobenius Λ M Ω p e card i

private theorem twistChase {C : Type*} [Category* C] (T : C ⥤ C) {A B A' B' : C}
    (b₁ : A ≅ A') (b₂ : B ≅ B') (v : A' ⟶ B') (g : A' ⟶ A')
    (f₁ : A ⟶ T.obj A) (f₂ : B ⟶ T.obj B) (h₁ : A' ⟶ T.obj A') (h₂ : B' ⟶ T.obj B')
    (q₁ : b₁.hom ≫ h₁ = f₁ ≫ T.map b₁.hom) (q₂ : b₂.hom ≫ h₂ = f₂ ≫ T.map b₂.hom)
    (q : v ≫ h₂ = g ≫ h₁ ≫ T.map v) :
    (b₁.hom ≫ v ≫ b₂.inv) ≫ f₂ =
      (b₁.hom ≫ g ≫ b₁.inv) ≫ f₁ ≫ T.map (b₁.hom ≫ v ≫ b₂.inv) := by
  have solve {X Y : C} (b : X ≅ Y) (f : X ⟶ T.obj X) (h : Y ⟶ T.obj Y)
      (eq : b.hom ≫ h = f ≫ T.map b.hom) : f = b.hom ≫ h ≫ T.map b.inv := by
    rw [← Category.assoc,eq,Category.assoc,← T.map_comp,b.hom_inv_id,T.map_id,Category.comp_id]
  rw [solve b₁ f₁ h₁ q₁,solve b₂ f₂ h₂ q₂]
  have cancel : T.map b₁.inv ≫ T.map b₁.hom = 𝟙 _ := by rw [← T.map_comp,b₁.inv_hom_id,T.map_id]
  simp only [Functor.map_comp,Category.assoc,Iso.inv_hom_id_assoc]
  rw [← Category.assoc (T.map b₁.inv),cancel,Category.id_comp,← Category.assoc v h₂,q]
  simp only [Category.assoc]

theorem permutationBaseChangeIso_frobenius (rel : (F W) ≫ c.hom = c.hom ≫ (F U) ≫ d)
    (M : ModuleCat.{1} Λ) :
    ((permutationBaseChangeIso Λ i j Ω c hc).app M).hom ≫ (η j M) =
      (((β i).app M).hom ≫ (δ).app M ≫ ((β i).app M).inv) ≫ (η i M) ≫
        (pf (F Y)).map ((permutationBaseChangeIso Λ i j Ω c hc).app M).hom := by
  exact twistChase (pf (F Y)) ((β i).app M) ((β j).app M) ((u).app M) ((δ).app M)
    _ _ _ _ (arithmeticSquare Λ i Ω p e card M) (arithmeticSquare Λ j Ω p e card M)
    (congrArg (fun f ↦ NatTrans.app f M) (geometricSquare Λ i j Ω p e card c hc d hd rel))

end DimensionGrowth.Deligne
