/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDerivedBaseChangePasting
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDerivedBaseChangePasting
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperBaseChangeFibre
import all DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperBaseChangeFibre
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChange
import all DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleBaseChangeResolutionPasting

/-! Exact evaluation of the derived square for a higher direct image.
The comparison uses the canonical sections isomorphisms at both ends. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace DimensionGrowth.EtaleBaseChange.DerivedComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {C D A : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
  [Category* D] [Abelian D] [Category* A] [Abelian A]
  (T : C ⥤ D) [T.Additive] (E : D ⥤ A) [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E] (H : C ⥤ A) [H.Additive]
local notation "I" X:arg => InjectiveResolution.of X
local notation "CC" P:arg => (P).mapHomologicalComplex (.up ℕ)

private theorem identityLift (F : C) (q : ℕ) :
    homologyMap ((CC H).map (pullbackResolutionLift (𝟭 C) F)) q =
      homologyMap ((CC H).map ((Functor.mapHomologicalComplexIdIso C (.up ℕ)).hom.app (I F).cocomplex)) q := by
  have : QuasiIso (augmentation (𝟭 C) F) := by unfold augmentation; infer_instance
  apply lift_independent (augmentation (𝟭 C) F) (I F) H
  rw [pullbackResolutionLift_aug]
  simp only [augmentation, singleMapHomologicalComplex_id_inv_app, Category.assoc]
  rw [NatTrans.naturality]
  simp

/-- A square that identifies direct image followed by an exact functor with another
functor induces the canonical exact-postcomposition isomorphism in each degree. -/
theorem deriveSquare_exactPostcomp (e : T ⋙ E ≅ H) (F : C) (q : ℕ) :
    (deriveSquare (U := 𝟭 C) (B := H) (e.hom ≫ H.leftUnitor.inv) q).app F =
      (exactPostcomp T E H e q).hom.app F := by
  let a := ((e.hom ≫ H.leftUnitor.inv).mapHomologicalComplex (.up ℕ)).app (I F).cocomplex
  let g := (Functor.mapHomologicalComplexIdIso C (.up ℕ)).hom.app (I F).cocomplex
  let c := (Functor.mapHomologicalComplexCompIso e (.up ℕ)).hom.app (I F).cocomplex
  have h : a ≫ (CC H).map g = c := by
    ext n : 1
    simp [a, g, c, Functor.mapHomologicalComplexCompIso, Functor.mapHomologicalComplexIdIso]
  have w : homologyMap (complexComparison T E (𝟭 C) H (e.hom ≫ H.leftUnitor.inv) F) q = homologyMap c q := by
    change homologyMap (a ≫ (CC H).map (pullbackResolutionLift (𝟭 C) F)) q = _
    rw [homologyMap_comp, identityLift, ← homologyMap_comp, h]
  let K := (CC T).obj (I F).cocomplex
  let p := (I F).isoRightDerivedObj T q
  let z := (I F).isoRightDerivedObj H q
  change (E.map p.hom ≫ ((K.sc q).mapHomologyIso E).inv) ≫
    homologyMap (complexComparison T E (𝟭 C) H (e.hom ≫ H.leftUnitor.inv) F) q ≫ z.inv = _
  rw [w]
  simp only [exactPostcomp, NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc]
  rfl

section Evaluation

variable {C₀ C₁ D₀ D₁ A : Type*}
  [Category* C₀] [Abelian C₀] [EnoughInjectives C₀] [Category* C₁] [Abelian C₁] [EnoughInjectives C₁]
  [Category* D₀] [Abelian D₀] [Category* D₁] [Abelian D₁] [Category* A] [Abelian A]
  {T₀ : C₀ ⥤ D₀} {T₁ : C₁ ⥤ D₁} {U : C₀ ⥤ C₁} {V : D₀ ⥤ D₁} {E₀ : D₀ ⥤ A} {E₁ : D₁ ⥤ A}
  {H₀ : C₀ ⥤ A} {H₁ : C₁ ⥤ A}
  [T₀.Additive] [T₁.Additive] [U.Additive] [V.Additive] [E₀.Additive] [E₁.Additive] [H₀.Additive] [H₁.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
  [PreservesFiniteLimits E₀] [PreservesFiniteColimits E₀] [PreservesFiniteLimits E₁] [PreservesFiniteColimits E₁]

/-- Compare two exact evaluations of a square with a map of sections. Agreement
on sheaves before deriving implies agreement on all higher direct images. -/
theorem deriveSquare_evaluation (α : T₀ ⋙ V ⟶ U ⋙ T₁) (γ : E₀ ⟶ V ⋙ E₁)
    (e₀ : T₀ ⋙ E₀ ≅ H₀) (e₁ : T₁ ⋙ E₁ ≅ H₁) (β : H₀ ⋙ 𝟭 A ⟶ U ⋙ H₁)
    (h : ∀ G, e₀.hom.app G ≫ β.app G =
      γ.app (T₀.obj G) ≫ E₁.map (α.app G) ≫ e₁.hom.app (U.obj G)) (F : C₀) (q : ℕ) :
    (exactPostcomp T₀ E₀ H₀ e₀ q).hom.app F ≫ (deriveSquare (V := 𝟭 A) β q).app F =
      γ.app ((T₀.rightDerived q).obj F) ≫ E₁.map ((deriveSquare α q).app F) ≫
        (exactPostcomp T₁ E₁ H₁ e₁ q).hom.app (U.obj F) := by
  let b₀ : T₀ ⋙ E₀ ⟶ 𝟭 C₀ ⋙ H₀ := e₀.hom ≫ H₀.leftUnitor.inv
  let b₁ : T₁ ⋙ E₁ ⟶ 𝟭 C₁ ⋙ H₁ := e₁.hom ≫ H₁.leftUnitor.inv
  let l := TwoSquare.whiskerLeft
    (TwoSquare.whiskerRight (TwoSquare.vComp b₀ β) E₀.rightUnitor.inv) U.leftUnitor.hom
  let r := TwoSquare.whiskerLeft
    (TwoSquare.whiskerRight (TwoSquare.vComp α b₁) γ) U.rightUnitor.hom
  have eq : l = r := by
    ext G : 2
    simpa [l, r, b₀, b₁, TwoSquare.vComp_app, TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app] using h G
  have w := congrArg (fun t ↦ (deriveSquare (T := T₀) (B := H₁) (U := U) (V := E₀) t q).app F) eq
  dsimp only [l, r] at w
  rw [deriveSquare_whiskerLeft, deriveSquare_whiskerLeft, deriveSquare_whiskerRight, deriveSquare_whiskerRight,
    deriveSquare_vComp, deriveSquare_vComp] at w
  simp only [b₀, b₁, deriveSquare_exactPostcomp, Functor.leftUnitor_hom_app, Functor.rightUnitor_hom_app,
    Functor.rightUnitor_inv_app, Category.id_comp, Functor.id_map,
    Functor.id_obj, Category.assoc] at w
  let t := (H₁.rightDerived q).map (𝟙 (U.obj F))
  have : IsIso t := by dsimp only [t]; infer_instance
  change _ ≫ (deriveSquare β q).app F ≫ t = _ ≫ _ ≫ _ ≫ t at w
  apply (cancel_mono t).mp
  simpa only [Category.assoc] using w

end Evaluation

end DimensionGrowth.EtaleBaseChange.DerivedComparison
