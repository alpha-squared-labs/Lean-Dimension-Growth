/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneOpenFrobeniusTransport

/-! Inverting a Frobenius descent square after extension by zero. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Frobenius Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (Λ : Type) [CommRing Λ] {k : Type} [Field k] [Fintype k]
  {X Y : Over (Spec (.of k))} (j : X ⟶ Y) [IsOpenImmersion j.left]
  (Ω : Type) [Field Ω] [Algebra k Ω]
local notation "a" S:arg => fieldBaseChangeProj S Ω
local notation "j₀" => fieldBaseChangeMap j Ω
local notation "pf" i:arg => etaleModuleDirectImage.{0,0} Λ i
local notation "pb" i:arg => etaleModuleInverseImage.{0,0} Λ i
local notation "ex" i:arg => etaleModuleExtensionByZero.{0,0} Λ i
local notation "P" => pb (a X)
local notation "I" => (ex j.left) ⋙ (pb (a Y))
private theorem inverseDescentSquare {C : Type*} [Category* C] (T : C ⥤ C) {A B : C}
    (z : A ≅ B) (f : A ⟶ T.obj A) (g : B ⟶ T.obj B) (d : A ⟶ A)
    (rel : z.hom ≫ g = d ≫ f ≫ T.map z.hom) (naturality : d ≫ f = f ≫ T.map d) :
    g ≫ T.map z.inv = z.inv ≫ f ≫ T.map d := by
  apply (cancel_epi z.hom).mp
  rw [Iso.hom_inv_id_assoc,← Category.assoc,rel]
  simpa only [Category.assoc,← T.map_comp,z.hom_inv_id,T.map_id,Category.comp_id] using naturality

variable (p e : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^e)
local notation "F" S:arg => geometricFrobeniusBaseChange S Ω p e card
local notation "η" S:arg => frobeniusBaseChangeTwist.{0,0} Λ S Ω p e card

/-- A geometric isomorphism corrected by an arithmetic automorphism on the
open gives the inverse conjugacy on the ambient extension by zero. -/
theorem geometricOpenInverse_frobenius {G H : EtaleModules.{0,0} Λ X.left}
    (v : (P).obj G ≅ (P).obj H) (b : G ⟶ G)
    (rel : v.hom ≫ (η X).app H = (P).map b ≫ (η X).app G ≫ (pf (F X)).map v.hom) :
    (η Y).app ((ex j.left).obj H) ≫ (pf (F Y)).map (geometricOpenExtensionMap Λ j Ω v.inv) =
      geometricOpenExtensionMap Λ j Ω v.inv ≫ (η Y).app ((ex j.left).obj G) ≫ (pf (F Y)).map ((I).map b) := by
  let z := geometricOpenExtensionIso Λ j Ω v
  have h := geometricOpenExtensionMap_frobenius Λ j Ω p e card v.hom b rel
  have hn := (η Y).naturality ((ex j.left).map b)
  have hi : z.inv = geometricOpenExtensionMap Λ j Ω v.inv := by
    simp [z,geometricOpenExtensionIso,geometricOpenExtensionMap,Category.assoc]
  rw [← hi]
  exact inverseDescentSquare (pf (F Y)) z _ _ _ h hn

end DimensionGrowth.Deligne
