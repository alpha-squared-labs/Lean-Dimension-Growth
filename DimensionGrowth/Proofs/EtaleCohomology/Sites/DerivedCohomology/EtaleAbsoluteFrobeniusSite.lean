/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePullbackLocallyConstant
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.BafflingTheoremIdentity

/-! The inverse image in the project and the Frobenius descent of Stacks
03SR use the same functor on small étale neighbourhoods. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Frobenius Stacks.EtaleCohomology
namespace DimensionGrowth.EtaleCompactSections

variable {X Y : Scheme.{0}} (f : X ⟶ Y) (A : Type*) [Category* A]
  [HasLimitsOfSize.{0,0} A] [HasColimitsOfSize.{0,0} A] [HasWeakSheafify X.smallEtaleTopology A]

/-- The project inverse image and the Stacks Kan extension construction
are canonically isomorphic, as left adjoints of the same direct image. -/
def arithmeticPullbackStacksIso
    [∀ F : Y.Etaleᵒᵖ ⥤ A, (smallEtaleBaseChange f).op.HasLeftKanExtension F] :
    arithmeticPullback f A ≅ Functor.sheafPullbackConstruction.sheafPullback
      (smallEtaleBaseChange f) A Y.smallEtaleTopology X.smallEtaleTopology :=
  ((etaleBaseChange f).sheafAdjunctionContinuous A Y.smallEtaleTopology X.smallEtaleTopology).leftAdjointUniq
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (smallEtaleBaseChange f)
      A Y.smallEtaleTopology X.smallEtaleTopology)

variable (X) (p : ℕ) [Fact p.Prime] (hX : IsInCharacteristic X p) {e : ℕ} (he : e ≠ 0)

/-- Stacks' relative Frobenius on étale neighbourhoods induces the
canonical trivialization of the project's pullback by absolute Frobenius. -/
def stacksAbsoluteFrobeniusInverseImageIso :
    arithmeticPullback (absoluteFrobeniusPow X p hX e) A ≅ 𝟭 _ := by
  let s := absoluteFrobeniusPowEtaleSiteIso X p hX he
  let r := etaleSheafPushforwardComparison X _ s A
  let adj := (etaleBaseChange (absoluteFrobeniusPow X p hX e)).sheafAdjunctionContinuous A
    X.smallEtaleTopology X.smallEtaleTopology
  exact adj.leftAdjointUniq (Adjunction.id.ofNatIsoRight r)

/-- If both Kan extensions are available, this is exactly the Stacks
03SR isomorphism after identifying the two inverse images. -/
theorem stacksAbsoluteFrobeniusInverseImageIso_eq
    [∀ F : X.Etaleᵒᵖ ⥤ A, (smallEtaleBaseChange (absoluteFrobeniusPow X p hX e)).op.HasLeftKanExtension F] :
    (stacksAbsoluteFrobeniusInverseImageIso X A p hX he).hom =
      (arithmeticPullbackStacksIso (absoluteFrobeniusPow X p hX e) A).hom ≫
        (etaleSheafInverseImageComparison X _ (absoluteFrobeniusPowEtaleSiteIso X p hX he) A).hom := by
  symm
  exact Adjunction.leftAdjointUniq_trans _ _ _

section Cohomology
open CategoryTheory.Abelian
set_option quotPrecheck false
local notation "Ab" => AddCommGrpCat.{1}
local notation "J" => X.smallEtaleTopology
local notation "φ" => absoluteFrobeniusPow X p hX e
variable [HasSheafify X.smallEtaleTopology Ab] [HasExt.{1} (Sheaf X.smallEtaleTopology Ab)]

/-- The canonical Stacks restriction along the absolute factor, followed by
the project's inverse-image identification, acts as the identity in every
degree for arbitrary abelian sheaves. -/
theorem stacksAbsoluteFrobenius_restriction (F : Sheaf (J) Ab) (i : ℕ) (x : F.H.{1} i) :
    Sheaf.H.map ((stacksAbsoluteFrobeniusInverseImageIso X Ab p hX he).hom.app F) i
      (Sheaf.H.map ((arithmeticPullbackStacksIso (φ) Ab).inv.app F) i
        (etaleCohomologyRestrictionMap.{0,0,1} (φ) F i x)) = x := by
  let s := absoluteFrobeniusPowEtaleSiteIso X p hX he
  let β := etaleSheafPullbackComparison.{0,0} X (φ) s
  let : (etaleAbelianInverseImage.{0,0} (φ)).Additive := etaleAbelianInverseImage_additive.{0,0} _
  let : PreservesFiniteLimits (etaleAbelianInverseImage.{0,0} (φ)) :=
    etaleAbelianInverseImage_preservesFiniteLimits.{0,0} _
  let : (etaleAbelianInverseImage.{0,0} (φ)).IsLeftAdjoint :=
    etaleAbelianInverseImage_isLeftAdjoint.{0,0} _
  let M := AddCommGrpCat.of (ULift.{1} ℤ)
  have h : ((etaleAbelianInverseImageConstantIso.{0,0} (φ)).app M).hom =
      (β.app ((constantSheaf (J) Ab).obj M)).hom :=
    etaleAbelianInverseImageConstantIso_hom_app.{0,0} (φ) s M
  have coeff : ((etaleAbelianInverseImageConstantIso.{0,0} (φ)).app M).inv =
      (β.app ((constantSheaf (J) Ab).obj M)).inv := congrArg Iso.inv (Iso.ext h)
  rw [← Sheaf.H.map_comp_apply, stacksAbsoluteFrobeniusInverseImageIso_eq X Ab p hX he,
    NatTrans.comp_app, Iso.inv_hom_id_app_assoc]
  change Sheaf.H.map (β.hom.app F) i (etaleCohomologyRestrictionMap.{0,0,1} (φ) F i x) = x
  rw [Sheaf.H.map_apply, etaleCohomologyRestrictionMap_apply.{0,0,1}, Ext.comp_assoc_of_third_deg_zero,
    coeff, Ext.mapExactFunctor_comp_mk₀_natTransApp x (F := etaleAbelianInverseImage.{0,0} (φ)) β.hom,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  simp [M]
end Cohomology

end DimensionGrowth.EtaleCompactSections
