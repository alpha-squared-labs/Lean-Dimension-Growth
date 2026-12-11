/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneTwistGeometricCompact
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportTwistTransportNatural

/-! The degreewise linear map used for Frobenius transport. Keeping
the map explicit allows it to be compared across coefficient precisions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Stacks.Frobenius Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  Sheaf.monoidalCategory etaleModuleInverseImageSheafPullbackMonoidal etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits etaleModuleDirectImage_preservesFiniteColimits_of_universalHomeomorphism
local instance (Λ : Type) [CommRing Λ] (S : Scheme.{0}) : (S.smallEtaleTopology.W (A := ModuleCat.{1} Λ)).IsMonoidal :=
  isMonoidal_W_etaleModules (Λ := Λ) S
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (Λ : Type) [CommRing Λ] {k : Type} [Field k] [Fintype k] {X : Scheme.{0}}
  (f : X ⟶ Spec (.of k)) (J : CompactificationOf (Over.mk f)) (Ω : Type) [Field Ω] [Algebra k Ω]
local notation "Y" => fieldBaseChange (Over.mk J.toBase) Ω
local notation "I" => etaleModuleInverseImage.{0,0} Λ (fieldBaseChangeProj (Over.mk J.toBase) Ω)
local notation "E" => etaleModuleExtensionByZero.{0,0} Λ J.immersion
local notation "F" G:arg => (I).obj ((E).obj G)
local notation "H" n:arg => compactSupportSheafCohomology.{0} Λ f J Ω n
local notation "R" n:arg => (etaleModuleGlobalSections.{0,0} Λ (Y)).rightDerivedPlus n
local notation "e" G:arg n:arg => compactSupportFrobeniusSingleIso.{0} Λ f J Ω G n
local instance : EnoughInjectives (EtaleModules.{0,0} Λ (fieldBaseChange (Over.mk J.toBase) Ω)) := etaleModules_enoughInjectives.{0,0} Λ _
variable {G G' : EtaleModules.{0,0} Λ X}

def geometricCompactMap (v : (F G) ⟶ (F G')) (n : ℤ) : (H n).obj G ⟶ (H n).obj G' :=
  (e G n).hom ≫ (R n).map v ≫ (e G' n).inv

omit [Fintype k] in
theorem geometricCompactMap_arithmetic (v : G ⟶ G') (n : ℤ) :
    geometricCompactMap Λ f J Ω ((I).map ((E).map v)) n = (H n).map v := by
  let eq := compactSupportFrobeniusSingleIso_hom_naturality.{0} Λ f Ω J v n
  change (H n).map v ≫ (e G' n).hom = (e G n).hom ≫ _ at eq
  rw [geometricCompactMap,← Category.assoc,← eq,Category.assoc,Iso.hom_inv_id,Category.comp_id]

omit [Fintype k] in
theorem geometricCompactMap_comp {G'' : EtaleModules.{0,0} Λ X}
    (v : (F G) ⟶ (F G')) (w : (F G') ⟶ (F G'')) (n : ℤ) :
    geometricCompactMap Λ f J Ω (v ≫ w) n = geometricCompactMap Λ f J Ω v n ≫ geometricCompactMap Λ f J Ω w n := by
  simp only [geometricCompactMap,Functor.map_comp,Category.assoc,Iso.inv_hom_id_assoc]

def geometricCompactIso (v : (F G) ≅ (F G')) (n : ℤ) : (H n).obj G ≅ (H n).obj G' :=
  (e G n) ≪≫ (R n).mapIso v ≪≫ (e G' n).symm

variable (p n₀ : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^n₀)
local notation "π" => geometricFrobeniusBaseChange (Over.mk J.toBase) Ω p n₀ card
local notation "τ" => frobeniusBaseChangeTwist.{0,0} Λ (Over.mk J.toBase) Ω p n₀ card
local notation "pf" => etaleModuleDirectImage.{0,0} Λ (π)
local notation "φ" n:arg => compactSupportSheafFrobenius.{0} Λ f J Ω p n₀ card n
local notation "c₀" => Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ (Y).smallEtaleTopology
local notation "Ψ" T:arg n:arg => (compactSupportFrobeniusSingleIsoExt.{0} Λ f J Ω T n).addCommGroupIsoToAddEquiv

omit [Fintype k] in
private theorem geometricCompactMap_ext (v : (F G) ⟶ (F G')) (n : ℕ) (x : (H (n:ℤ)).obj G) :
    (Ψ G' n) ((geometricCompactMap Λ f J Ω v n).hom x) =
      ((Ψ G n) x).comp (Ext.mk₀ v) (add_zero n) := by
  let h := etaleModuleRightDerivedPlusIsoExt_hom_naturality_of_commRing.{0} Λ v n
  let t := (e G n).hom.hom x
  have eq := congrArg (fun a ↦ AddCommGrpCat.Hom.hom a t) h
  change (etaleModuleRightDerivedPlusIsoExt.{0} Λ _ (F G') n).hom.hom
    ((e G' n).hom.hom ((geometricCompactMap Λ f J Ω v n).hom x)) = _
  have reduce : geometricCompactMap Λ f J Ω v n ≫ (e G' n).hom = (e G n).hom ≫ (R (n:ℤ)).map v := by
    simp only [geometricCompactMap, Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have r := congrArg (fun a ↦ ModuleCat.Hom.hom a x) reduce
  exact (congrArg ((etaleModuleRightDerivedPlusIsoExt.{0} Λ _ (F G') n).hom.hom) r).trans eq

/-- Transport of canonical compact Frobenius by a specified geometric
linear map. The map also applies to coefficient transitions. -/
theorem geometricCompactMap_frobenius (v : (F G) ⟶ (F G')) (b : G' ⟶ G')
    (q : (τ).app ((E).obj G) ≫ (pf).map v =
      v ≫ (τ).app ((E).obj G') ≫ (pf).map ((I).map ((E).map b))) (n : ℕ) :
    (φ n).app G ≫ geometricCompactMap Λ f J Ω v n =
      geometricCompactMap Λ f J Ω v n ≫ (φ n).app G' ≫ (H (n:ℤ)).map b := by
  have : EnoughInjectives (EtaleModules.{0,0} Λ (Y)) := etaleModules_enoughInjectives Λ _
  have hπ : ∀ (D : EtaleModules.{0,0} Λ X) y, (Ψ D n) (((φ n).app D).hom y) =
      Stacks.ExtCup.adjunctionExtMap (etaleModuleInverseImage.{0,0} Λ (π)) (pf)
        (etaleModuleInverseImageAdj.{0,0} Λ (π)) (F D)
        (((Ψ D n) y).comp (Ext.mk₀ ((τ).app ((E).obj D))) (add_zero n)) := by
    intro D y
    have h := compactSupportFrobeniusSingleIsoExt_canonical_apply Λ f J Ω p n₀ card D n ((Ψ D n) y)
    rwa [show ((compactSupportFrobeniusSingleIsoExt.{0} Λ f J Ω D n).inv).hom ((Ψ D n) y) = y from
      (Ψ D n).symm_apply_apply y] at h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (Ψ G' n).injective
  change (Ψ G' n) ((geometricCompactMap Λ f J Ω v n).hom (((φ n).app G).hom x)) =
    (Ψ G' n) (((H (n:ℤ)).map b).hom (((φ n).app G').hom ((geometricCompactMap Λ f J Ω v n).hom x)))
  rw [← geometricCompactMap_arithmetic Λ f J Ω b,geometricCompactMap_ext,geometricCompactMap_ext,
    hπ,hπ,geometricCompactMap_ext]
  let adj := etaleModuleInverseImageAdj.{0,0} Λ (π)
  refine (Stacks.ExtCup.adjunctionExtMap_comp_mk₀ _ _ adj v _).symm.trans (Eq.trans ?_
    (Stacks.ExtCup.adjunctionExtMap_comp_mk₀ _ _ adj ((I).map ((E).map b)) _))
  apply congrArg (Stacks.ExtCup.adjunctionExtMap _ _ adj (F G'))
  simp only [Ext.comp_assoc_of_third_deg_zero,Ext.mk₀_comp_mk₀,q,Category.assoc]

end DimensionGrowth.Deligne
