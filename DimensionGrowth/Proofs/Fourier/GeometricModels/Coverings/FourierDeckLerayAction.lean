/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactDeckLeray
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteDeckBaseChange
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesCtfPullback

/-! Identify pullback by the identity on arbitrary direct images. This
removes the horizontal identity sides of the Leray square for finite deck
actions on a compactification. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Opposite
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ] {X Y : Scheme.{0}} (f : X ⟶ Y)
local notation "sh" S:arg => EtaleModules.{0,0} Λ S
local notation "M" => ModuleCat.{1} Λ
local notation "P₀" S:arg => etaleModuleInverseImage.{0,0} Λ (𝟙 S)
local notation "F" => etaleModuleDirectImage.{0,0} Λ f
local notation "G" => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "η" => etaleModuleDerivedDirectImageUnboundedUnit.{0,0} Λ f
local notation "iP" S:arg => etaleModuleInverseImageIdIso.{0,0} Λ S
local notation "iF" S:arg => etaleModuleDirectImageIdIso.{0,0} Λ S
local notation "ad" S:arg => etaleModuleInverseImageAdj.{0,0} Λ (𝟙 S)
local notation "idA" S:arg => Adjunction.id.ofNatIsoRight (iF S).symm
local notation "w" => (Category.id_comp f).trans (Category.comp_id f).symm
local notation "B" => etaleModuleBaseChangeGeneral.{0,0} Λ f (𝟙 Y) (𝟙 X) f (w)
local notation "BC" => etaleModuleDerivedBaseChangeGeneral.{0,0} Λ f (𝟙 Y) (𝟙 X) f (w)
local notation "qF" k₀:arg => (k₀).mapDerivedCategoryFactors
local notation "cx" k₀:arg => (k₀).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "deg" τ:arg => NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)

private theorem identityUnit (S : Scheme.{0}) (H : sh S) :
    (ad S).unit.app H ≫ (iF S).hom.app ((P₀ S).obj H) = (iP S).inv.app H := by
  have u := Adjunction.unit_leftAdjointUniq_hom_app (ad S) (idA S) H
  have n := (iF S).hom.naturality ((iP S).hom.app H)
  dsimp only [Functor.id_map,Functor.id_obj] at n
  apply (cancel_mono ((iP S).app H).hom).mp
  change (_ ≫ _) ≫ (iP S).hom.app H = (iP S).inv.app H ≫ (iP S).hom.app H
  rw [Category.assoc,← n,← Category.assoc]
  change (ad S).unit.app H ≫ _ = _ at u
  unfold etaleModuleInverseImageIdIso
  erw [u]
  change (𝟙 _ ≫ (iF S).inv.app H) ≫ (iF S).hom.app H = _
  simp only [Category.id_comp,Iso.inv_hom_id_app]

/-- Direct image composition with the identity on the target acts by the
canonical direct image along that identity. -/
theorem deckDirectImage_rightUnit (H : sh X) :
    (etaleModuleDirectImageComp.{0,0} Λ f (𝟙 Y) f (Category.comp_id f).symm).hom.app H =
      (iF Y).hom.app ((F).obj H) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  rw [etaleModuleDirectImageComp_hom_app_hom_app,smallEtaleBaseChangeComp'_id_hom_app f (𝟙 Y) rfl]
  simp [etaleModuleDirectImageIdIso,smallEtaleBaseChangeIdOf]
  rfl

/-- Horizontal identity base change on sheaves, under the canonical
identity comparisons for inverse image. -/
theorem identitySquare_sheaf (H : sh X) :
    (B).app H ≫ (F).map ((iP X).hom.app H) = (iP Y).hom.app ((F).obj H) := by
  have h := etaleModuleBaseChange_id_app.{0,0} Λ f H (w) (Category.id_comp f).symm (Category.comp_id f).symm
  rw [etaleModuleDirectImageComp_id_left_hom_app,deckDirectImage_rightUnit,← (F).map_comp,identityUnit] at h
  have n := (iF Y).hom.naturality ((B).app H)
  dsimp only [Functor.id_map,Functor.id_obj] at n
  erw [n] at h
  rw [← Category.assoc] at h
  erw [identityUnit Λ Y ((F).obj H)] at h
  apply (cancel_epi ((iP Y).app _).inv).mp
  change (iP Y).inv.app _ ≫ (B).app H ≫ (F).map ((iP X).hom.app H) = (iP Y).inv.app _ ≫ (iP Y).hom.app _
  rw [← Category.assoc,← h,← (F).map_comp,(iP X).inv_hom_id_app,(F).map_id,(iP Y).inv_hom_id_app]
  rfl

private theorem identityComplex (K : CochainComplex (sh X) ℤ) :
    (deg (B)).app K ≫ (cx (F)).map (deckIdentityComplex Λ X K) = deckIdentityComplex Λ Y ((cx (F)).obj K) := by
  ext n : 1
  change (B).app (K.X n) ≫ (F).map ((iP X).hom.app _ ≫ 𝟙 _) = (iP Y).hom.app _ ≫ 𝟙 _
  simp only [Category.comp_id,identitySquare_sheaf]

/-- Identity base change commutes with the unbounded direct image,
including for the open immersion in the compactification. -/
theorem identitySquare_derived :
    (BC) ≫ Functor.whiskerRight (deckDerivedId Λ X).hom (G) =
      Functor.whiskerLeft (G) (deckDerivedId Λ Y).hom := by
  let U := Stacks.Homology.DerivedSquare.cochainDerivedSquareUnit (E' := P₀ Y) (η)
  refine Functor.rightDerived_ext _ U (HomologicalComplex.quasiIso (sh X) (ComplexShape.up ℤ)) _ _ _ ?_
  apply NatTrans.ext
  funext K
  let FK := (cx (F)).obj K
  let PK := (cx (P₀ X)).obj K
  have fac : U.app K = (qF (P₀ Y)).inv.app FK ≫ (P₀ Y).mapDerivedCategory.map ((η).app K) := by
    have e : (Functor.mapHomologicalComplexCompIso (Iso.refl ((F) ⋙ (P₀ Y))) (ComplexShape.up ℤ)).inv.app K = 𝟙 _ := by
      ext
      simp
    simp [U,Stacks.Homology.DerivedSquare.cochainDerivedSquareUnit,e,FK]
  have h := etaleModuleDerivedBaseChange_fac_general.{0,0} Λ f (𝟙 Y) (𝟙 X) f (w) K
  have n := (deckDerivedId Λ Y).hom.naturality ((η).app K)
  have n' := (η).naturality (deckIdentityComplex Λ X K)
  change U.app K ≫ (BC).app (DerivedCategory.Q.obj K) ≫ (G).map ((deckDerivedId Λ X).hom.app (DerivedCategory.Q.obj K)) =
    U.app K ≫ (deckDerivedId Λ Y).hom.app ((G).obj (DerivedCategory.Q.obj K))
  let a := (qF (P₀ Y)).inv.app FK
  let b := (P₀ Y).mapDerivedCategory.map ((η).app K)
  let c := (BC).app (DerivedCategory.Q.obj K)
  let d := (G).map ((deckDerivedId Λ X).hom.app (DerivedCategory.Q.obj K))
  have hh : (a ≫ b) ≫ c = DerivedCategory.Q.map ((deg (B)).app K) ≫ (η).app PK ≫
      (G).map ((qF (P₀ X)).inv.app K) := by rw [Category.assoc]; exact h
  rw [fac]
  change (a ≫ b) ≫ c ≫ d = (a ≫ b) ≫ (deckDerivedId Λ Y).hom.app _
  rw [← Category.assoc (a ≫ b),hh]
  change (_ ≫ _ ≫ _) ≫ (G).map ((deckDerivedId Λ X).hom.app _) = _
  simp only [Category.assoc]
  rw [← (G).map_comp,deckDerivedId_factors]
  change DerivedCategory.Q.map ((deg (B)).app K) ≫ (η).app PK ≫ (G).map (DerivedCategory.Q.map (deckIdentityComplex Λ X K)) =
    a ≫ b ≫ (deckDerivedId Λ Y).hom.app _
  change DerivedCategory.Q.map ((cx (F)).map (deckIdentityComplex Λ X K)) ≫ (η).app K =
    (η).app PK ≫ (G).map (DerivedCategory.Q.map (deckIdentityComplex Λ X K)) at n'
  change b ≫ (deckDerivedId Λ Y).hom.app _ = (deckDerivedId Λ Y).hom.app (DerivedCategory.Q.obj FK) ≫ (η).app K at n
  rw [← n',n,← Category.assoc a,deckDerivedId_factors,← Category.assoc,← DerivedCategory.Q.map_comp,identityComplex]

section Compactification
variable {V U Z S : Scheme.{0}} (g : V ⟶ U) [IsFinite g] (j : U ⟶ S) (i : V ⟶ Z)
    (π : Z ⟶ S) [IsFinite π] (w₀ : g ≫ j = i ≫ π)
    (a : V ≅ V) (d : Z ≅ Z) (hg : a.hom ≫ g = g) (hi : a.hom ≫ i = i ≫ d.hom) (hπ : d.hom ≫ π = π)
local notation "pb" k:arg => etaleModuleDerivedInverseImageGeneral.{0,0} Λ k
local notation "pf" k:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ k
local notation "base" => etaleModuleDerivedBaseChangeGeneral.{0,0} Λ
local notation "lr" => etaleModuleDerivedDirectImageUnboundedLerayIso.{0,0} Λ
local notation "L" => ((lr) g j (g ≫ j) rfl).symm ≪≫ (lr) i π (g ≫ j) w₀
local notation "over" h₀:arg f₀:arg => (h₀).trans (Category.comp_id f₀).symm
/-- The actual Leray comparison of the compactification intertwines the
finite derived deck actions defined geometrically on both covers. -/
theorem finiteDeckAction_compactLeray (E : DerivedCategory (sh V)) (u : (pb a.hom).obj E ⟶ E) :
    let v := ((base) i d.hom a.hom i hi).app E ≫ (pf i).map u
    (L).hom.app E ≫ finiteDerivedDeckAction Λ π d hπ ((pf i).obj E) v =
      (pf j).map (finiteDerivedDeckAction Λ g a hg E u) ≫ (L).hom.app E := by
  let v := ((base) i d.hom a.hom i hi).app E ≫ (pf i).map u
  let D := finiteDerivedDeckAction Λ π d hπ ((pf i).obj E) v
  let A := finiteDerivedDeckAction Λ g a hg E u
  let T := pb (𝟙 S)
  let S₁ := (deckDerivedId Λ S)
  let U₁ := (deckDerivedId Λ U)
  let J := (base) j (𝟙 S) (𝟙 U) j ((Category.id_comp j).trans (Category.comp_id j).symm)
  let e := (L).hom.app E
  have x := phaseCompactLeray_descent Λ g j i π w₀ a.hom (𝟙 U) d.hom (𝟙 S) (over hg g)
    ((Category.id_comp j).trans (Category.comp_id j).symm) hi (over hπ π) E u
  have out := finiteDerivedDeckAction_baseChange Λ π d hπ ((pf i).obj E) v
  have inp := finiteDerivedDeckAction_baseChange Λ g a hg E u
  have neu := NatTrans.congr_app (identitySquare_derived Λ j) ((pf g).obj E)
  change J.app ((pf g).obj E) ≫ (pf j).map (U₁.hom.app _) = S₁.hom.app _ at neu
  change T.map e ≫ ((base) π (𝟙 S) d.hom π (over hπ π)).app _ ≫ (pf π).map v =
    (J.app _ ≫ (pf j).map (((base) g (𝟙 U) a.hom g (over hg g)).app _ ≫ (pf g).map u)) ≫ e at x
  rw [out,inp,Functor.map_comp,← Category.assoc (J.app _),neu] at x
  change T.map e ≫ S₁.hom.app _ ≫ D = (S₁.hom.app _ ≫ (pf j).map A) ≫ e at x
  have nat : T.map e ≫ S₁.hom.app _ = S₁.hom.app _ ≫ e := S₁.hom.naturality e
  rw [← Category.assoc,nat,Category.assoc,Category.assoc] at x
  exact (cancel_epi (S₁.hom.app _)).mp x

end Compactification

end DimensionGrowth.Fourier
