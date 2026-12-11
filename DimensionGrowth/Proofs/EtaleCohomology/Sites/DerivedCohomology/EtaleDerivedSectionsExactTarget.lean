/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDerivedSectionsEvaluation
public import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcomposeNaturality
import all StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import all DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperBaseChangeFibre

/-! Compatibility of the derived pullback of sections with exact postcomposition. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace DimensionGrowth.EtaleBaseChange.DerivedComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {A B C : Type*} [Category* A] [Abelian A] [EnoughInjectives A]
  [Category* B] [Abelian B] [Category* C] [Abelian C] (T : A ⥤ B) [T.Additive]
  (E : B ⥤ C) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
local notation "CC" f:arg => (f).mapHomologicalComplex (.up ℕ)

/-- Exact postcomposition commutes with the comparison with an arbitrary
injective resolution. -/
theorem postcomp_on_resolution {F : A} (I : InjectiveResolution F) (q : ℕ) :
    (T.rightDerivedCompIso E q).inv.app F ≫ (I.isoRightDerivedObj (T ⋙ E) q).hom =
      E.map (I.isoRightDerivedObj T q).hom ≫ ((((CC T).obj I.cocomplex).sc q).mapHomologyIso E).inv := by
  obtain ⟨φ, hφ⟩ := (HomotopyCategory.quotient A (.up ℕ)).map_surjective I.iso.hom
  have eq := Functor.rightDerivedCompIsoOfPreservesLeftHomology_eq_rightDerivedCompIso
    (𝟭 A) T E q (fun _ ↦ inferInstance)
  have ev := NatTrans.congr_app (congrArg Iso.hom eq) F
  change _ = (T.rightDerivedCompIso E q).inv.app F at ev
  rw [← ev]
  change _ ≫ (HomotopyCategory.homologyFunctor C (.up ℕ) q).map
      (((T ⋙ E).mapHomotopyCategory (.up ℕ)).map I.iso.hom ≫
        (((T ⋙ E).mapHomotopyCategoryFactors (.up ℕ)).app I.cocomplex).hom) ≫
      ((HomotopyCategory.homologyFunctorFactors C (.up ℕ) q).app _).hom =
    E.map ((HomotopyCategory.homologyFunctor B (.up ℕ) q).map
      ((T.mapHomotopyCategory (.up ℕ)).map I.iso.hom ≫
        ((T.mapHomotopyCategoryFactors (.up ℕ)).app I.cocomplex).hom) ≫
      ((HomotopyCategory.homologyFunctorFactors B (.up ℕ) q).app _).hom) ≫ _
  rw [← hφ]
  with_unfolding_all
    change ((((CC T).obj (injectiveResolution F).cocomplex).sc q).mapHomologyIso E).inv ≫
      (homologyMap (((CC (T ⋙ E)).map φ) ≫ 𝟙 _) q ≫ 𝟙 _) =
      E.map (homologyMap (((CC T).map φ) ≫ 𝟙 _) q ≫ 𝟙 _) ≫
        ((((CC T).obj I.cocomplex).sc q).mapHomologyIso E).inv
  simp only [Category.comp_id]
  exact (ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor B (.up ℕ) q).map ((CC T).map φ)) E).symm

theorem exactPostcomp_refl_eq (F : A) (q : ℕ) :
    (exactPostcomp T E (T ⋙ E) (Iso.refl _) q).hom.app F = (T.rightDerivedCompIso E q).inv.app F := by
  let I := InjectiveResolution.of F
  let L := (CC T).obj I.cocomplex
  let c := (Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ E)) (.up ℕ)).hom.app I.cocomplex
  have hc : c = 𝟙 ((CC (T ⋙ E)).obj I.cocomplex) := by
    ext n : 1
    rfl
  apply (cancel_mono (I.isoRightDerivedObj (T ⋙ E) q).hom).mp
  rw [postcomp_on_resolution]
  change (E.map (I.isoRightDerivedObj T q).hom ≫ (L.sc q |>.mapHomologyIso E).inv ≫
    homologyMap c q ≫ (I.isoRightDerivedObj (T ⋙ E) q).inv) ≫ (I.isoRightDerivedObj (T ⋙ E) q).hom = _
  have hcq := congrArg (homologyMap · q) hc
  have hcq' := hcq.trans (homologyMap_id _ _)
  rw [hcq']
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (E.map (I.isoRightDerivedObj T q).hom ≫ ·) (Category.comp_id ((L.sc q).mapHomologyIso E).inv)

variable {A' : Type*} [Category* A'] [Abelian A'] [EnoughInjectives A']
  (P : A ⥤ A') [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P] (G : A' ⥤ B) [G.Additive]

/-- Deriving a pullback of sections commutes with exact change of the target
category, under the canonical right-derived postcomposition isomorphism. -/
theorem deriveSquare_exactTarget (r : T ⟶ P ⋙ G) (F : A) (q : ℕ) :
    (T.rightDerivedCompIso E q).inv.app F ≫
      (deriveSquare (V := 𝟭 C) (U := P)
        ((T ⋙ E).rightUnitor.hom ≫ Functor.whiskerRight r E ≫ (Functor.associator P G E).hom) q).app F =
      E.map ((deriveSquare (V := 𝟭 B) (U := P) (T.rightUnitor.hom ≫ r) q).app F) ≫
        (G.rightDerivedCompIso E q).inv.app (P.obj F) := by
  let β := (T ⋙ E).rightUnitor.hom ≫ Functor.whiskerRight r E ≫ (Functor.associator P G E).hom
  let α := T.rightUnitor.hom ≫ r
  have h := deriveSquare_evaluation (V := 𝟭 B) (U := P) α E.leftUnitor.inv
    (Iso.refl (T ⋙ E)) (Iso.refl (G ⋙ E)) β (fun W ↦ by simp [β, α]) F q
  simpa only [exactPostcomp_refl_eq, Functor.leftUnitor_inv_app, Category.id_comp] using h

end DimensionGrowth.EtaleBaseChange.DerivedComparison
