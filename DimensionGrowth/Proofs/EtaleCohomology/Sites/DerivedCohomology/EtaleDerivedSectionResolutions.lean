/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDerivedBaseChangePasting
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChange
import all DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleBaseChangeResolutionPasting
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDerivedBaseChangePasting

/-! Compute the derived pullback of sections on arbitrary injective resolutions,
using the homotopy uniqueness of a lift of the coaugmentation. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace DimensionGrowth.EtaleBaseChange.DerivedComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {C C' D : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
  [Category* C'] [Abelian C'] [EnoughInjectives C'] [Category* D] [Abelian D]
  (P : C ⥤ C') [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (T : C ⥤ D) (G : C' ⥤ D) [T.Additive] [G.Additive] (r : T ⟶ P ⋙ G)
local notation "CC" f:arg => (f).mapHomologicalComplex (.up ℕ)
local notation "ntCC" f:arg => NatTrans.mapHomologicalComplex f (.up ℕ)
local notation "I₀" Z:arg => InjectiveResolution.of Z

private theorem identityHomology (S : ShortComplex D) :
    (S.mapHomologyIso (𝟭 D)).inv = 𝟙 S.homology := by
  have hc : (S.mapCyclesIso (𝟭 D)).hom = 𝟙 S.cycles := by
    apply (cancel_mono S.iCycles).mp
    exact (S.mapCyclesIso_hom_iCycles (𝟭 D)).trans (Category.id_comp _).symm
  have hi : (S.mapCyclesIso (𝟭 D)).inv = 𝟙 S.cycles := by
    have z := (S.mapCyclesIso (𝟭 D)).inv_hom_id
    rw [hc] at z
    exact (Category.comp_id _).symm.trans z
  apply (cancel_epi S.homologyπ).mp
  have w := S.map_homologyπ_comp_mapHomologyIso_inv (𝟭 D)
  change S.homologyπ ≫ _ = (S.mapCyclesIso (𝟭 D)).inv ≫ S.homologyπ at w
  exact (w.trans ((congrArg (· ≫ S.homologyπ) hi).trans (Category.id_comp _))).trans (Category.comp_id _).symm

private theorem deriveSquare_identity_formula (Z : C) (q : ℕ) :
    (deriveSquare (V := 𝟭 D) (U := P) (T.rightUnitor.hom ≫ r) q).app Z =
      ((I₀ Z).isoRightDerivedObj T q).hom ≫
        homologyMap ((ntCC r).app (I₀ Z).cocomplex ≫ (CC G).map (pullbackResolutionLift P Z)) q ≫
        ((I₀ (P.obj Z)).isoRightDerivedObj G q).inv := by
  let K := (CC T).obj (I₀ Z).cocomplex
  let φ := pullbackResolutionLift P Z
  have h : ((T.rightUnitor.hom ≫ r).mapHomologicalComplex (.up ℕ)).app (I₀ Z).cocomplex =
      (ntCC r).app (I₀ Z).cocomplex := by
    ext n : 1
    exact Category.id_comp _
  change (((I₀ Z).isoRightDerivedObj T q).hom ≫ ((K.sc q).mapHomologyIso (𝟭 D)).inv) ≫
    homologyMap (((T.rightUnitor.hom ≫ r).mapHomologicalComplex (.up ℕ)).app (I₀ Z).cocomplex ≫
      (CC G).map φ) q ≫ ((I₀ (P.obj Z)).isoRightDerivedObj G q).inv = _
  rw [identityHomology, h]
  exact congrArg (fun k ↦ k ≫ _ ) (Category.comp_id (((I₀ Z).isoRightDerivedObj T q).hom))

/-- Compute the derived comparison on any pair of injective resolutions using
any lift of the pullback of their augmentations. -/
theorem deriveSquare_on_resolutions (Z : C) (I : InjectiveResolution Z) (J : InjectiveResolution (P.obj Z))
    (φ : (CC P).obj I.cocomplex ⟶ J.cocomplex) (hφ : P.map (I.ι.f 0) ≫ φ.f 0 = J.ι.f 0) (q : ℕ) :
    (deriveSquare (V := 𝟭 D) (U := P) (T.rightUnitor.hom ≫ r) q).app Z =
      (I.isoRightDerivedObj T q).hom ≫ homologyMap ((ntCC r).app I.cocomplex ≫ (CC G).map φ) q ≫
        (J.isoRightDerivedObj G q).inv := by
  let v := InjectiveResolution.desc (𝟙 Z) I (I₀ Z)
  let w := InjectiveResolution.desc (𝟙 (P.obj Z)) J (I₀ (P.obj Z))
  let u := pullbackResolutionLift P Z
  have hv : (I.isoRightDerivedObj T q).hom =
      ((I₀ Z).isoRightDerivedObj T q).hom ≫ homologyMap ((CC T).map v) q := by
    refine ((congrArg (· ≫ (I.isoRightDerivedObj T q).hom) ((T.rightDerived q).map_id Z)).trans (Category.id_comp _)).symm.trans ?_
    exact InjectiveResolution.isoRightDerivedObj_hom_naturality (𝟙 Z) (I₀ Z) I v (InjectiveResolution.desc_commutes_zero ..) T q
  have hw : ((I₀ (P.obj Z)).isoRightDerivedObj G q).inv =
      homologyMap ((CC G).map w) q ≫ (J.isoRightDerivedObj G q).inv := by
    refine ((congrArg (((I₀ (P.obj Z)).isoRightDerivedObj G q).inv ≫ ·) ((G.rightDerived q).map_id _)).trans (Category.comp_id _)).symm.trans ?_
    exact InjectiveResolution.isoRightDerivedObj_inv_naturality (𝟙 (P.obj Z)) (I₀ (P.obj Z)) J w
        (InjectiveResolution.desc_commutes_zero ..) G q
  have hq : QuasiIso (augmentation P Z) := by unfold augmentation; infer_instance
  have comm : augmentation P Z ≫ u ≫ w = augmentation P Z ≫ (CC P).map v ≫ φ := by
    rw [← Category.assoc, pullbackResolutionLift_aug]
    apply from_single_hom_ext
    have h₀ := InjectiveResolution.desc_commutes_zero (𝟙 Z) I (I₀ Z)
    have h₁ := InjectiveResolution.desc_commutes_zero (𝟙 (P.obj Z)) J (I₀ (P.obj Z))
    simp only [Category.id_comp] at h₀ h₁
    have aug : (augmentation P Z).f 0 = P.map ((I₀ Z).ι.f 0) := by simp [augmentation]
    simp only [comp_f, aug, Functor.mapHomologicalComplex_map_f]
    change (I₀ (P.obj Z)).ι.f 0 ≫ w.f 0 =
      P.map ((I₀ Z).ι.f 0) ≫ P.map (v.f 0) ≫ φ.f 0
    rw [h₁, ← Category.assoc, ← P.map_comp, h₀, hφ]
  have hLift := lift_independent (augmentation P Z) J G (u ≫ w) ((CC P).map v ≫ φ) comm q
  have hr := (ntCC r).naturality v
  rw [deriveSquare_identity_formula, hv, hw]
  simp only [homologyMap_comp,Category.assoc]
  apply congrArg (((I₀ Z).isoRightDerivedObj T q).hom ≫ ·)
  simp only [Functor.map_comp, homologyMap_comp] at hLift
  rw [reassoc_of% hLift]
  have hn := congrArg (fun f ↦ homologyMap f q) hr
  simp only [homologyMap_comp] at hn
  exact ((reassoc_of% hn) (homologyMap ((CC G).map φ) q ≫ (J.isoRightDerivedObj G q).inv)).symm

/-- In degree zero the derived square is the ordinary section comparison
between the two degree-zero identifications. -/
theorem deriveSquare_on_sections_zero [PreservesFiniteLimits T] (Z : C) :
    (deriveSquare (V := 𝟭 D) (U := P) (T.rightUnitor.hom ≫ r) 0).app Z =
      T.rightDerivedZeroIsoSelf.hom.app Z ≫ r.app Z ≫ G.toRightDerivedZero.app (P.obj Z) := by
  apply (cancel_epi (T.toRightDerivedZero.app Z)).mp
  have h := higher_zero_unit T (𝟭 D) P G (T.rightUnitor.hom ≫ r) Z
  change T.toRightDerivedZero.app Z ≫ _ = (𝟙 _ ≫ r.app Z) ≫ G.toRightDerivedZero.app (P.obj Z) at h
  rw [Functor.rightDerivedZeroIsoSelf_inv_hom_id_app_assoc]
  change T.toRightDerivedZero.app Z ≫ higher T (𝟭 D) P G (T.rightUnitor.hom ≫ r) Z 0 = _
  exact h.trans (congrArg (· ≫ G.toRightDerivedZero.app (P.obj Z)) (Category.id_comp _))

end DimensionGrowth.EtaleBaseChange.DerivedComparison
