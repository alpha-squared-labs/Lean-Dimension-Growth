/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleBaseChangeResolutionPasting
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChange
import all DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleBaseChangeResolutionPasting

/-! Pasting the actual derived base-change transformations. The horizontal functors
are exact. Direct images can be arbitrary additive functors. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace DimensionGrowth.EtaleBaseChange.DerivedComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

section ExactFunctor

variable {A B C : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B] [Category* C] [Abelian C]
  (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

private theorem homologyIso_comp (S : ShortComplex A) :
    S.mapHomologyIso (F ⋙ G) = (S.map F).mapHomologyIso G ≪≫ G.mapIso (S.mapHomologyIso F) := by
  have e := (S.homologyData.left.map F).mapHomologyIso_eq G
  rw [e]
  simp only [ShortComplex.mapHomologyIso, Functor.mapIso_symm, Iso.trans_assoc,
    Iso.symm_self_id, Iso.trans_refl]
  let a := S.homologyData.left.map (F ⋙ G)
  let b := (S.homologyData.left.map F).map G
  have c : a.cyclesIso.hom = b.cyclesIso.hom := by
    apply (cancel_mono a.i).mp
    exact a.cyclesIso_hom_comp_i.trans b.cyclesIso_hom_comp_i.symm
  apply Iso.ext
  apply (cancel_epi ((S.map (F ⋙ G)).homologyπ)).mp
  exact a.homologyπ_comp_homologyIso_hom.trans
    ((congrArg (· ≫ a.π) c).trans b.homologyπ_comp_homologyIso_hom.symm)

end ExactFunctor

section Composite

variable {C₀ C₁ C₂ D₀ D₁ D₂ : Type*}
  [Category* C₀] [Abelian C₀] [EnoughInjectives C₀]
  [Category* C₁] [Abelian C₁] [EnoughInjectives C₁]
  [Category* C₂] [Abelian C₂] [EnoughInjectives C₂]
  [Category* D₀] [Abelian D₀] [Category* D₁] [Abelian D₁] [Category* D₂] [Abelian D₂]
  {T : C₀ ⥤ D₀} {B : C₁ ⥤ D₁} {D : C₂ ⥤ D₂}
  {U : C₀ ⥤ C₁} {U' : C₁ ⥤ C₂} {V : D₀ ⥤ D₁} {V' : D₁ ⥤ D₂}
  [T.Additive] [B.Additive] [D.Additive] [U.Additive] [U'.Additive] [V.Additive] [V'.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U] [PreservesFiniteLimits U'] [PreservesFiniteColimits U']
  [PreservesFiniteLimits V] [PreservesFiniteColimits V] [PreservesFiniteLimits V'] [PreservesFiniteColimits V']
  (α : T ⋙ V ⟶ U ⋙ B) (β : B ⋙ V' ⟶ U' ⋙ D)
local notation "I" X:arg => InjectiveResolution.of X
local notation "CC" P:arg => (P).mapHomologicalComplex (.up ℕ)

omit [PreservesFiniteLimits V] [PreservesFiniteColimits V] [PreservesFiniteLimits V'] [PreservesFiniteColimits V'] in
private theorem chain_paste (F : C₀) (q : ℕ) :
    homologyMap (complexComparison T (V ⋙ V') (U ⋙ U') D (TwoSquare.vComp α β) F) q =
      homologyMap ((CC V').map (complexComparison T V U B α F) ≫
        complexComparison B V' U' D β (U.obj F)) q := by
  let a := (α.mapHomologicalComplex (.up ℕ)).app (I F).cocomplex
  let b := (β.mapHomologicalComplex (.up ℕ)).app ((CC U).obj (I F).cocomplex)
  let b' := (β.mapHomologicalComplex (.up ℕ)).app (I (U.obj F)).cocomplex
  let u := pullbackResolutionLift U F
  let u' := pullbackResolutionLift U' (U.obj F)
  have onTerms : ((TwoSquare.vComp α β).mapHomologicalComplex (.up ℕ)).app (I F).cocomplex =
      (CC V').map a ≫ b := by
    ext i : 1
    exact TwoSquare.vComp_app α β _
  have nat : (CC V').map ((CC B).map u) ≫ b' = b ≫ (CC D).map ((CC U').map u) :=
    (β.mapHomologicalComplex (.up ℕ)).naturality u
  change homologyMap (((TwoSquare.vComp α β).mapHomologicalComplex (.up ℕ)).app (I F).cocomplex ≫ (CC D).map (pullbackResolutionLift (U ⋙ U') F)) q =
    homologyMap ((CC V').map (a ≫ (CC B).map u) ≫ b' ≫ (CC D).map u') q
  rw [onTerms, homologyMap_comp, resolutionLift_pasting, ← homologyMap_comp]
  apply congrArg (fun f ↦ homologyMap f q)
  simp only [Functor.map_comp, Category.assoc]
  exact congrArg ((CC V').map a ≫ ·) ((reassoc_of% nat) ((CC D).map u')).symm

/-- The right-derived comparison attached to a square whose horizontal
pullbacks are exact. -/
def deriveSquare (q : ℕ) : T.rightDerived q ⋙ V ⟶ U ⋙ B.rightDerived q :=
  higherNat T V U B α q

/-- The comparison for the outer rectangle in a composite of base-change
squares is the composite of the two higher comparisons in every degree. -/
theorem deriveSquare_vComp (F : C₀) (q : ℕ) :
    (deriveSquare (TwoSquare.vComp α β) q).app F =
      V'.map ((deriveSquare α q).app F) ≫ (deriveSquare β q).app (U.obj F) := by
  let K := (CC T).obj (I F).cocomplex
  let L := (CC B).obj (I (U.obj F)).cocomplex
  let c := complexComparison T V U B α F
  let d := complexComparison B V' U' D β (U.obj F)
  let p := (I F).isoRightDerivedObj T q
  let e := (I (U.obj F)).isoRightDerivedObj B q
  let z := (I (U'.obj (U.obj F))).isoRightDerivedObj D q
  have nat : V'.map (homologyMap c q) ≫ ((L.sc q).mapHomologyIso V').inv =
      (((K.sc q).map V).mapHomologyIso V').inv ≫ homologyMap ((CC V').map c) q :=
    ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor _ _ q).map c) V'
  change (V'.map (V.map p.hom) ≫ ((K.sc q).mapHomologyIso (V ⋙ V')).inv) ≫
    homologyMap (complexComparison _ _ _ _ (TwoSquare.vComp α β) F) q ≫ z.inv =
    V'.map ((V.map p.hom ≫ ((K.sc q).mapHomologyIso V).inv) ≫ homologyMap c q ≫ e.inv) ≫
      (V'.map e.hom ≫ ((L.sc q).mapHomologyIso V').inv) ≫ homologyMap d q ≫ z.inv
  rw [chain_paste, homologyIso_comp]
  simp only [homologyMap_comp, Iso.trans_inv, Functor.mapIso_inv, Functor.map_comp,
    Category.assoc, Iso.inv_hom_id_map_assoc]
  exact congrArg (fun t ↦ V'.map (V.map p.hom) ≫ V'.map ((K.sc q).mapHomologyIso V).inv ≫ t)
    (((reassoc_of% nat) (homologyMap d q ≫ z.inv)).symm)

end Composite

section ChangeOfFunctors

variable {C E D A : Type*} [Category* C] [Abelian C] [EnoughInjectives C] [Category* E] [Abelian E] [EnoughInjectives E]
  [Category* D] [Abelian D] [Category* A] [Abelian A] {T : C ⥤ D} {B : E ⥤ A} [T.Additive] [B.Additive]
  {U U' : C ⥤ E} {V V' : D ⥤ A} [U.Additive] [U'.Additive] [V.Additive] [V'.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U] [PreservesFiniteLimits U'] [PreservesFiniteColimits U']
  [PreservesFiniteLimits V] [PreservesFiniteColimits V] [PreservesFiniteLimits V'] [PreservesFiniteColimits V']
local notation "I" X:arg => InjectiveResolution.of X
local notation "CC" P:arg => (P).mapHomologicalComplex (.up ℕ)

private theorem lift_change (σ : U ⟶ U') (F : C) (q : ℕ) :
    let b := (σ.mapHomologicalComplex (.up ℕ)).app (I F).cocomplex
    let k := InjectiveResolution.desc (σ.app F) (I (U'.obj F)) (I (U.obj F))
    homologyMap ((CC B).map (b ≫ pullbackResolutionLift U' F)) q =
      homologyMap ((CC B).map (pullbackResolutionLift U F ≫ k)) q := by
  dsimp only
  have : QuasiIso (augmentation U F) := by unfold augmentation; infer_instance
  apply lift_independent (augmentation U F) (I (U'.obj F)) B
  have w : augmentation U F ≫ (σ.mapHomologicalComplex (.up ℕ)).app (I F).cocomplex =
      (CochainComplex.single₀ _).map (σ.app F) ≫ augmentation U' F := by
    dsimp only [augmentation]
    rw [Category.assoc, (σ.mapHomologicalComplex (.up ℕ)).naturality (I F).ι]
    erw [natTransMapHomologicalComplex_app_single_obj]
    simp [Category.assoc]
  rw [← Category.assoc, w, Category.assoc, pullbackResolutionLift_aug, ← Category.assoc, pullbackResolutionLift_aug,
    InjectiveResolution.desc_commutes]

/-- Changing the coefficient inverse image acts through the corresponding
map on the right-derived direct image. -/
theorem deriveSquare_whiskerLeft (α : T ⋙ V ⟶ U ⋙ B) (σ : U ⟶ U') (F : C) (q : ℕ) :
    (deriveSquare (TwoSquare.whiskerLeft α σ) q).app F =
      (deriveSquare α q).app F ≫ (B.rightDerived q).map (σ.app F) := by
  let a := (α.mapHomologicalComplex (.up ℕ)).app (I F).cocomplex
  let b := (σ.mapHomologicalComplex (.up ℕ)).app (I F).cocomplex
  let k := InjectiveResolution.desc (σ.app F) (I (U'.obj F)) (I (U.obj F))
  let z := (I (U.obj F)).isoRightDerivedObj B q
  let z' := (I (U'.obj F)).isoRightDerivedObj B q
  have terms : ((TwoSquare.whiskerLeft α σ).mapHomologicalComplex (.up ℕ)).app (I F).cocomplex =
      a ≫ (CC B).map b := by ext n : 1; rfl
  have hk := InjectiveResolution.isoRightDerivedObj_inv_naturality (σ.app F) (I (U.obj F)) (I (U'.obj F))
    k (InjectiveResolution.desc_commutes_zero ..) B q
  change (pulledHomology T V F q).hom ≫ homologyMap (_ ≫ (CC B).map (pullbackResolutionLift U' F)) q ≫ z'.inv =
    ((pulledHomology T V F q).hom ≫ homologyMap (a ≫ (CC B).map (pullbackResolutionLift U F)) q ≫ z.inv) ≫ _
  rw [terms, Category.assoc a, ← Functor.map_comp, homologyMap_comp, lift_change, Functor.map_comp,
    homologyMap_comp, homologyMap_comp]
  simp only [Category.assoc]
  rw [hk]
  rfl

/-- Changing the inverse image on the base acts on the source of the
higher comparison before base change. -/
theorem deriveSquare_whiskerRight (α : T ⋙ V ⟶ U ⋙ B) (τ : V' ⟶ V) (F : C) (q : ℕ) :
    (deriveSquare (TwoSquare.whiskerRight α τ) q).app F =
      τ.app ((T.rightDerived q).obj F) ≫ (deriveSquare α q).app F := by
  let K := (CC T).obj (I F).cocomplex
  let c := complexComparison T V U B α F
  let p := (I F).isoRightDerivedObj T q
  let e := (I (U.obj F)).isoRightDerivedObj B q
  let u := (τ.mapHomologicalComplex (.up ℕ)).app K
  have eq : complexComparison T V' U B (TwoSquare.whiskerRight α τ) F = u ≫ c := by
    ext i : 1
    exact Category.assoc _ _ _
  have hu : homologyMap u q = ((K.sc q).mapHomologyIso V').hom ≫ τ.app (K.homology q) ≫
      ((K.sc q).mapHomologyIso V).inv := (K.sc q).homologyMap_mapNatTrans τ
  change (V'.map p.hom ≫ ((K.sc q).mapHomologyIso V').inv) ≫ homologyMap (complexComparison T V' U B (TwoSquare.whiskerRight α τ) F) q ≫ e.inv =
    τ.app _ ≫ (V.map p.hom ≫ ((K.sc q).mapHomologyIso V).inv) ≫ homologyMap c q ≫ e.inv
  rw [eq, homologyMap_comp, hu]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact (reassoc_of% (τ.naturality p.hom)) _

end ChangeOfFunctors

end DimensionGrowth.EtaleBaseChange.DerivedComparison
