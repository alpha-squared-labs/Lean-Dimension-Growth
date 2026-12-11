/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleGlobalSectionsBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteCoefficientExt
import all DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitSectionsEvaluation
import all DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteCoefficientExt
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePullbackLocallyConstant

/-! On the small étale sites, evaluating a map from the rank-one constant sheaf
at one commutes with pullback to any scheme. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections EtaleBaseChange Stacks.EtaleCohomology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasExt.standard
variable {R : Type} [CommRing R] {X Y : Scheme.{0}} (i : Y ⟶ X)
local notation "M" => ModuleCat.{0} R
local notation "L" => ModuleCat.of R R
local notation "Sh" T:arg => Sheaf (Scheme.smallEtaleTopology T) M
local notation "C" T:arg => (constantSheaf (Scheme.smallEtaleTopology T) M).obj L
local notation "pb" => arithmeticPullback i M
local notation "bc" => etaleBaseChange i
local notation "B" T:arg => op (baseObject T)
local notation "ε" T:arg => (toSheafify (Scheme.smallEtaleTopology T) ((Functor.const _).obj L))
local notation "e" => arithmeticPullbackConstant M i L

/-- The section corepresented by a sheaf morphism is its value on the constant one. -/
theorem sectionsConstantHom_inv_apply (F : Sh X) (t : C X ⟶ F) :
    ((sectionsConstantHom (R := R) X).inv.app F t).down =
      ((ε X).app (B X) ≫ t.hom.app (B X)) (1 : R) := by
  let hT : IsTerminal (baseObject X) := IsTerminal.ofUniqueHom (fun _ ↦ toBase _) (fun _ h ↦ eq_toBase h)
  change (constantSheafAdj X.smallEtaleTopology M hT).homEquiv _ _ t (1 : R) = _
  rw [Adjunction.homEquiv_unit, constantSheafAdj, Adjunction.comp_unit_app]
  simp only [constantPresheafAdj_unit_app, Category.id_comp]
  rfl

/-- The inverse-image identification of the rank-one constant sheaf takes its
distinguished section to the restriction of the original distinguished section. -/
theorem pullback_constant_generator :
    (ε Y).app (B Y) ≫ (e).inv.hom.app (B Y) =
      (ε X).app (B X) ≫ (ordinarySectionsPullback i).app (C X) := by
  have : RepresentablyFlat (bc) := flat_of_preservesFiniteLimits _
  have : (bc).Final := final_of_representablyFlat _
  let l := (terminalEtalePullback i).inv.op
  have h := NatTrans.congr_app
    ((bc).whiskerLeft_toSheafify_comp_sheafPullbackConstantSheafIso_inv M X.smallEtaleTopology Y.smallEtaleTopology L) (B X)
  change (ε Y).app ((bc).op.obj (B X)) ≫ (e).inv.hom.app _ =
      (ε X).app (B X) ≫ ((smallEtaleModuleAdjunction i R).unit.app (C X)).hom.app (B X) at h
  change _ = (ε X).app (B X) ≫ ((smallEtaleModuleAdjunction i R).unit.app (C X)).hom.app (B X) ≫
    ((pb).obj (C X)).obj.map l
  let V := (bc).op.obj (B X)
  have gen := toSheafify_app_const_comp_map Y.smallEtaleTopology L l
  have nat : (C Y).obj.map l ≫ (e).inv.hom.app (B Y) =
      (e).inv.hom.app V ≫ ((pb).obj (C X)).obj.map l := (e).inv.hom.naturality l
  calc
    _ = ((ε Y).app V ≫ (C Y).obj.map l) ≫ (e).inv.hom.app (B Y) :=
      congrArg (· ≫ (e).inv.hom.app (B Y)) gen.symm
    _ = ((ε Y).app V ≫ (e).inv.hom.app V) ≫ ((pb).obj (C X)).obj.map l :=
      (Category.assoc _ _ _).trans ((congrArg ((ε Y).app V ≫ ·) nat).trans (Category.assoc _ _ _).symm)
    _ = _ := (congrArg (· ≫ ((pb).obj (C X)).obj.map l) h).trans (Category.assoc _ _ _)

/-- Evaluation of a map from the rank-one constant sheaf at one takes the
inverse-image map on constant-source Hom to ordinary restriction of sections. -/
theorem corepresentedSections_pullback (F : Sh X) (t : C X ⟶ F) :
    ((sectionsConstantHom (R := R) Y).inv.app ((pb).obj F) ((e).inv ≫ (pb).map t)).down =
      (ordinarySectionsPullback i).app F (((sectionsConstantHom (R := R) X).inv.app F t).down) := by
  rw [sectionsConstantHom_inv_apply, sectionsConstantHom_inv_apply]
  change ((ε Y).app (B Y) ≫ (e).inv.hom.app (B Y) ≫ ((pb).map t).hom.app (B Y)) _ = _
  rw [← Category.assoc, pullback_constant_generator, Category.assoc]
  have h := (ordinarySectionsPullback (R := R) i).naturality t
  change t.hom.app (B X) ≫ _ = _ ≫ ((pb).map t).hom.app (B Y) at h
  rw [← h]
  rfl

end DimensionGrowth.EtaleNearbyCycles
