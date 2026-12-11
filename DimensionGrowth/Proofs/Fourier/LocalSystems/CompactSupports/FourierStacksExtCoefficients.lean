/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleModuleConstantGenerator
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleExtComparisonMap
public import StacksFrontier.Algebra.Category.ModuleCat.ExtendScalarsFromInt
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleGlobalSectionsUnit

/-! On the small étale site the Ext functor out of the constant module sheaf
is naturally the cohomology of the underlying abelian sheaf. We use the
acyclicity criterion of Stacks 03FD in the coefficient universe of its
compact-support Ext groups. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
namespace DimensionGrowth
open EtaleCompactSections Stacks.Cohomology.GlobalSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (S : Scheme.{0}) (R : Type) [CommRing R]
local notation "J" => S.smallEtaleTopology
local notation "A" => AddCommGrpCat.{1}
local notation "M" => ModuleCat.{1} R
local notation "D" => forget₂ (M) (A)
local notation "U" => sheafCompose (J) (D)
local notation "ℤₛ" => (constantSheaf (J) (A)).obj (AddCommGrpCat.of (ULift.{1} ℤ))

local instance : HasSheafify (J) (A) :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance : EnoughInjectives (Sheaf (J) (A)) :=
  Sheaf.enoughInjectives_of_small.{1,1,0,1,2} (J) (A)
local instance : EnoughInjectives (Sheaf (J) (M)) :=
  Sheaf.enoughInjectives_of_small.{1,1,0,1,2} (J) (M)
local instance : HasExt.{1} (Sheaf (J) (A)) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} (J) (A)
  exact hasExt_of_enoughInjectives.{1} _
local instance : HasExt.{1} (Sheaf (J) (M)) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} (J) (M)
  exact hasExt_of_enoughInjectives.{1} _

private def scalarAdj :
    Sheaf.composeAndSheafify (J) (ModuleCat.extendScalarsFromInt.{1} R) ⊣ (U) :=
  Sheaf.adjunction (J) (ModuleCat.extendScalarsFromIntAdj.{1} R)

private theorem underlyingAcyclic (I : Sheaf (J) (M)) [Injective I]
    (n : ℕ) (e : Ext.{1} (ℤₛ) ((U).obj I) (n+1)) : e = 0 := by
  apply ModuleSheafCohomology.ext_eq_zero_of_adjunction _ _ (scalarAdj S R)
    (fun F : Sheaf (J) (A) ↦ ∀ V, Module.IsTorsionFree ℤ (F.obj.obj V))
    (fun f _ hG ↦ ModuleSheafCohomology.isTorsionFree_of_mono (J) f hG)
    (ModuleSheafCohomology.exists_isTorsionFree_epi (J)) ?_ I n _ ?_ e
  · intro C hC hP
    have := hC.mono_f
    change Mono ((presheafToSheaf (J) (M)).map _)
    have (V : S.Etaleᵒᵖ) : Mono ((Functor.whiskerRight C.f.hom
        (ModuleCat.extendScalarsFromInt.{1} R)).app V) := by
      let E := sheafToPresheaf (J) (A) ⋙ (evaluation S.Etaleᵒᵖ (A)).obj V
      obtain ⟨hE, hE'⟩ := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono E).mp
        inferInstance C hC
      have : Module.IsTorsionFree ℤ (C.map E).X₃ := hP V
      have : Mono (C.map E).f := hE'
      exact ModuleCat.mono_extendScalarsFromInt_map R (C.map E) hE
    have : Mono (Functor.whiskerRight C.f.hom (ModuleCat.extendScalarsFromInt.{1} R)) :=
      NatTrans.mono_of_mono_app _
    exact Functor.map_mono (presheafToSheaf (J) (M))
      (Functor.whiskerRight C.f.hom (ModuleCat.extendScalarsFromInt.{1} R))
  · exact ModuleSheafCohomology.isTorsionFree_sheafify (J) _ (fun _ ↦
      (Module.Flat.isTorsionFree : Module.IsTorsionFree ℤ (ULift.{1} ℤ)))

private def abelianSectionsCorepresentation :
    Sheaf.Γ (J) (A) ≅ preadditiveCoyoneda.obj (op (ℤₛ)) := by
  refine (NatIso.ofComponents (fun F ↦
    (((constantSheafΓAdj (J) (A)).homAddEquiv (AddCommGrpCat.of (ULift.{1} ℤ)) F).trans
      (AddCommGrpCat.uliftZMultiplesAddEquiv _)).toAddCommGrpIso) ?_).symm
  intro F G f
  ext x
  change (ℤₛ ⟶ F) at x
  change ((constantSheafΓAdj (J) (A)).homEquiv _ G (x ≫ f)) (ULift.up (1 : ℤ)) =
    ((Sheaf.Γ (J) (A)).map f)
      (((constantSheafΓAdj (J) (A)).homEquiv _ F x) (ULift.up (1 : ℤ)))
  rw [Adjunction.homEquiv_naturality_right]
  rfl

/-- Exactness of the functor forgetting the module structure on the small étale site. -/
scoped instance etaleForgetModuleAdditive : (U).Additive := ⟨by intros; rfl⟩
scoped instance etaleForgetModulePreservesFiniteLimits : PreservesFiniteLimits (U) := by
  have := (scalarAdj S R).isRightAdjoint
  infer_instance
scoped instance etaleForgetModulePreservesFiniteColimits : PreservesFiniteColimits (U) := by
  let adj := (ModuleCat.restrictCoextendScalarsAdj (Int.castRingHom R)).comp
    (Adjunction.ofIsLeftAdjoint (forget₂ (ModuleCat.{1} ℤ) (A)))
  let e : Sheaf.composeAndSheafify (J) (D) ≅ (U) :=
    Functor.isoWhiskerLeft (U) (asIso (sheafificationAdjunction (J) (A)).counit)
  have := ((Sheaf.adjunction (J) adj).ofNatIsoLeft e).isLeftAdjoint
  infer_instance

private def underlyingHomIso :
    preadditiveCoyoneda.obj (op (constantModuleSheaf R (J))) ≅ (U) ⋙ preadditiveCoyoneda.obj (op (ℤₛ)) := by
  let t : IsTerminal (baseObject S) := IsTerminal.ofUniqueHom (fun V ↦ toBase V) (fun _ h ↦ eq_toBase h)
  exact (moduleGlobalSectionsCorepresentation R (J)).symm ≪≫
    Functor.isoWhiskerRight (Sheaf.ΓNatIsoSheafSections (J) (M) t) (D) ≪≫
    Functor.isoWhiskerLeft (U) ((Sheaf.ΓNatIsoSheafSections (J) (A) t).symm ≪≫
      abelianSectionsCorepresentation S)

/-- The Stacks module Ext functor agrees in every degree with cohomology of
the underlying abelian sheaf, naturally in the sheaf of coefficients. -/
def fourierStacksUnderlyingExtIso (n : ℕ) :
    extFunctorObj (constantModuleSheaf R (J)) n ≅ (U) ⋙ Sheaf.functorH.{1} (J) n :=
  ModuleSheafCohomology.extComparisonIso (U) (ℤₛ) (constantModuleSheaf R (J))
    (underlyingAcyclic S R) (underlyingHomIso S R) n

private theorem sectionsAtTerminal {C B : Type*} [Category* C] [Category* B]
    {L : C ⥤ B} {G H : B ⥤ C} (a : L ⊣ G) (b : L ⊣ H) {P : C} {Q : B}
    (f : L.obj P ⟶ Q) :
    a.homEquiv _ _ f ≫ (a.rightAdjointUniq b).hom.app Q = b.homEquiv _ _ f := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
    (a.rightAdjointUniq b).hom.naturality, ← Category.assoc, Adjunction.unit_rightAdjointUniq_hom_app]

private theorem constantAdj_section {C B : Type*} [Category* C] [Category* B]
    (J' : GrothendieckTopology C) [HasWeakSheafify J' B] {V : C} (t : IsTerminal V)
    {P : B} {Q : Sheaf J' B} (f : (constantSheaf J' B).obj P ⟶ Q) :
    (constantSheafAdj J' B t).homEquiv _ _ f =
      (toSheafify J' ((Functor.const Cᵒᵖ).obj P)).app (op V) ≫ f.hom.app (op V) := by
  rw [Adjunction.homEquiv_unit, constantSheafAdj, Adjunction.comp_unit_app]
  simp only [constantPresheafAdj_unit_app, Category.id_comp]
  rfl

private theorem underlyingHomIso_identity :
    (underlyingHomIso S R).hom.app (constantModuleSheaf R (J)) (𝟙 _) =
      EtaleSiteComparison.moduleConstantGenerator S R := by
  let K := constantModuleSheaf R (J)
  let T : IsTerminal (baseObject S) := IsTerminal.ofUniqueHom (fun V ↦ toBase V) (fun _ h ↦ eq_toBase h)
  let m := (moduleGlobalSectionsCorepresentation R (J)).inv.app K (𝟙 K)
  let hM := Sheaf.ΓNatIsoSheafSections (J) (M) T
  let hA := Sheaf.ΓNatIsoSheafSections (J) (A) T
  let b := abelianSectionsCorepresentation S
  let c := EtaleSiteComparison.moduleConstantGenerator S R
  change b.hom.app ((U).obj K) (hA.inv.app _ (hM.hom.app K m)) = c
  apply ((b.app _).symm.addCommGroupIsoToAddEquiv).injective
  change (b.app _).inv ((b.app _).hom _) = (b.app _).inv c
  rw [CategoryTheory.Iso.hom_inv_id_apply]
  apply ((hA.app _).addCommGroupIsoToAddEquiv).injective
  change (hA.app _).hom ((hA.app _).inv _) = (hA.app _).hom _
  rw [CategoryTheory.Iso.inv_hom_id_apply]
  have hm := sectionsAtTerminal (constantSheafΓAdj (J) (M)) (constantSheafAdj (J) (M) T) (𝟙 K)
  have ha := sectionsAtTerminal (constantSheafΓAdj (J) (A)) (constantSheafAdj (J) (A) T) c
  change hM.hom.app K (((constantSheafΓAdj (J) (M)).homEquiv _ K (𝟙 K)) (ULift.up (1 : R))) =
    hA.hom.app ((U).obj K) (((constantSheafΓAdj (J) (A)).homEquiv _ _ c) (ULift.up (1 : ℤ)))
  have hm' := congrArg (fun f ↦ f (ULift.up (1 : R))) hm
  have ha' := congrArg (fun f ↦ f (ULift.up (1 : ℤ))) ha
  refine hm'.trans (Eq.trans ?_ ha'.symm)
  let V := op (baseObject S)
  have atOne := congrArg (fun f ↦ f (ULift.up (1 : ℤ)))
    (EtaleSiteComparison.moduleConstantGenerator_section S R V)
  have one : EtaleSiteComparison.integerToModuleUnit R (ULift.up (1 : ℤ)) = ULift.up (1 : R) := by
    change (1 : ℤ) • (1 : ULift.{1} R) = _
    rw [one_zsmul]
    rfl
  rw [constantAdj_section, constantAdj_section]
  change _ = (c.hom.app V) _
  change (c.hom.app V) _ = ((toSheafify (J) ((Functor.const S.Etaleᵒᵖ).obj
    (ModuleCat.of R (ULift.{1} R)))).app V) (EtaleSiteComparison.integerToModuleUnit R (ULift.up (1 : ℤ))) at atOne
  rw [one] at atOne
  exact atOne.symm

/-- On Yoneda classes the comparison forgets scalars and precomposes with
the morphism of constant sheaves induced by the ring unit. -/
theorem fourierStacksUnderlyingExtIso_apply {F : Sheaf (J) (M)} {n : ℕ}
    (z : Ext.{1} (constantModuleSheaf R (J)) F n) :
    ((fourierStacksUnderlyingExtIso S R n).hom.app F) z =
      (Ext.mk₀ (EtaleSiteComparison.moduleConstantGenerator S R)).comp (z.mapExactFunctor (U)) (zero_add n) := by
  exact (EtaleSiteComparison.extComparisonIso_apply (U) (underlyingAcyclic S R)
    (underlyingHomIso S R) z).trans (congrArg (fun c : (ℤₛ) ⟶ (U).obj (constantModuleSheaf R (J)) ↦
      (Ext.mk₀ c).comp (z.mapExactFunctor (U)) (zero_add n)) (underlyingHomIso_identity S R))

end DimensionGrowth
