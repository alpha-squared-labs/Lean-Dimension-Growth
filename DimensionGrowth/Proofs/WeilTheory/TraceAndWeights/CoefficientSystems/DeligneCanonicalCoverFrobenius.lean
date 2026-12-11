/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneFieldBaseChangeTwist
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LocallyConstantSelfMapTwist
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedImmersionTwistCompat
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ExtensionByZeroIntegralDirectImage

/-! The canonical Frobenius of a finite direct image of a constant sheaf
acts on the geometric cover by pulling back locally constant functions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Frobenius Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (Λ : Type) [CommRing Λ] (M : ModuleCat.{1} Λ) {E : Type} [Field E] [Fintype E]
  (X : Over (Spec (.of E))) (Ω : Type) [Field Ω] [Algebra E Ω]
  (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e)
local notation "a" X:arg => fieldBaseChangeProj X Ω
local notation "F" X:arg => geometricFrobeniusBaseChange X Ω p e card
local notation "η" X:arg => frobeniusBaseChangeTwist.{0,0} Λ X Ω p e card
local notation "pf" h:arg => etaleModuleDirectImage.{0,0} Λ h
local notation "pb" h:arg => etaleModuleInverseImage.{0,0} Λ h
local notation "C" Z:arg => etaleModuleConstantSheaf.{0,0} Λ M Z
local notation "lc" Z:arg => (locallyConstantCoefficient Λ Z).obj M

def geometricConstantFunctionsIso : (pb (a X)).obj (C X.left) ≅ lc (fieldBaseChange X Ω) :=
  ((etaleModuleInverseImageConstantIso.{0,0} Λ (a X)).app M) ≪≫
    smallEtaleConstantSheafIsoLocallyConstantMapsModule.{0,0} Λ _ M

private theorem canonicalConstantTwist :
    transportedConstantTwist.{0,0} Λ M (a X) (F X) ((η X).app (C X.left)) =
      constantSelfMapTwist.{0,0} Λ M (F X) := by
  obtain ⟨ρ,hρ⟩ := exists_pulledBackConstantSection_comp_frobeniusBaseChangeTwist Λ M X Ω p e card
  apply constantSheaf_hom_ext.{0,0} Λ M
  rw [constantSheafSection_comp_transportedConstantTwist.{0,0} Λ M _ _ _ ρ hρ,
    constantSheafSection_comp_constantSelfMapTwist]

theorem geometricConstantFunctionsIso_frobenius :
    (geometricConstantFunctionsIso Λ M X Ω).hom ≫ locallyConstantToDirectImage.{0,0} Λ M (F X) =
      (η X).app (C X.left) ≫ (pf (F X)).map (geometricConstantFunctionsIso Λ M X Ω).hom := by
  let b := (etaleModuleInverseImageConstantIso.{0,0} Λ (a X)).app M
  let c := smallEtaleConstantSheafIsoLocallyConstantMapsModule.{0,0} Λ (fieldBaseChange X Ω) M
  have h := canonicalConstantTwist Λ M X Ω p e card
  change b.inv ≫ _ ≫ (pf (F X)).map b.hom = _ at h
  change (b.hom ≫ c.hom) ≫ _ = _ ≫ (pf (F X)).map (b.hom ≫ c.hom)
  rw [← cancel_epi b.inv,Functor.map_comp]
  simp only [← Category.assoc,b.inv_hom_id,Category.id_comp]
  have k := constantSheafToLocallyConstant_comp_locallyConstantToDirectImage.{0,0} Λ M (F X)
  change c.hom ≫ _ = _ ≫ (pf (F X)).map c.hom at k
  simpa only [← Category.assoc] using k.trans (congrArg (· ≫ (pf (F X)).map c.hom) h.symm)

/-- Descent Frobenius on the arithmetic function sheaf is pullback of
functions on the canonical geometric fibre product. -/
theorem coefficientFunctionsPullback_frobenius :
    ((coefficientFunctionsPullback Λ (a X)).app M).hom ≫ locallyConstantToDirectImage.{0,0} Λ M (F X) =
      (η X).app (lc X.left) ≫ (pf (F X)).map ((coefficientFunctionsPullback Λ (a X)).app M).hom := by
  let c := ((constantCoefficientFunctionsIso Λ X.left).app M).inv
  let b := geometricConstantFunctionsIso Λ M X Ω
  have h := geometricConstantFunctionsIso_frobenius Λ M X Ω p e card
  have nat := (η X).naturality c
  change (pb (a X)).map c ≫ _ = _ ≫ (pf (F X)).map ((pb (a X)).map c) at nat
  change ((pb (a X)).map c ≫ b.hom) ≫ _ = _ ≫ (pf (F X)).map ((pb (a X)).map c ≫ b.hom)
  rw [Category.assoc, h, Functor.map_comp, ← Category.assoc, nat, Category.assoc]

variable {Z Y : Over (Spec (.of E))} (i : Z ⟶ Y)
local notation "π" => fieldBaseChangeMap i Ω
local notation "sq" => isPullback_fieldBaseChangeMap i Ω
local notation "β" => etaleModuleBaseChange Λ i.left (π) (a Y) (a Z) (fieldBaseChangeMap_comp_fst i Ω)
local notation "τ" => directImageTwistTransfer.{0,0} Λ (π) (F Z) (F Y)
  (geometricFrobeniusBaseChange_comp_fieldBaseChangeMap i p e card Ω)

set_option maxHeartbeats 1500000 in
/-- In the finite direct image used to form the permutation system,
the canonical arithmetic Frobenius twist agrees with the pullback on
cover functions followed by the direct-image composition isomorphism. -/
theorem coverFunctionsBaseChange_frobenius [IsIntegralHom i.left] :
    ((coverFunctionsBaseChange Λ i.left (π) (a Y) (a Z) (sq)).app M).hom ≫
        (pf (π)).map (locallyConstantToDirectImage.{0,0} Λ M (F Z)) ≫
        (τ).app (lc (fieldBaseChange Z Ω)) =
      (η Y).app ((pf i.left).obj (lc Z.left)) ≫ (pf (F Y)).map
        ((coverFunctionsBaseChange Λ i.left (π) (a Y) (a Z) (sq)).app M).hom := by
  let c := ((coefficientFunctionsPullback Λ (a Z)).app M).hom
  let b := (β).app (lc Z.left)
  have h := coefficientFunctionsPullback_frobenius Λ M Z Ω p e card
  have square := etaleModuleBaseChange_comp_frobeniusBaseChangeTwist Λ i p e card Ω (lc Z.left)
  have nat := (τ).naturality c
  change (pf (π)).map ((pf (F Z)).map c) ≫ _ = _ ≫ (pf (F Y)).map ((pf (π)).map c) at nat
  have eq := (pf (π)).congr_map h
  simp only [Functor.map_comp] at eq
  change (b ≫ (pf (π)).map c) ≫ _ ≫ _ = _ ≫ (pf (F Y)).map (b ≫ (pf (π)).map c)
  simp only [Functor.map_comp,Category.assoc]
  rw [← Category.assoc ((pf (π)).map c),eq,Category.assoc,nat]
  simpa only [b, Functor.comp_obj, Category.assoc] using congrArg (· ≫ (pf (F Y)).map ((pf (π)).map c)) square

end DimensionGrowth.Deligne
