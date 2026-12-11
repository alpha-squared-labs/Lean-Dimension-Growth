/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseBoundaryTransgression
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.GlobalPurity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.RelativeCurvePuritySupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LisseOpenUnitIsoProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageComposition

/-! In an arbitrary smooth pair, purity detects the boundary of the constant
sheaf without a global equation or a bound on the higher direct images. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
  Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (k : Type) [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime] (hi : IsUnit (ℓ : k))
  {X U Z : Scheme.{0}} [IsNormal X] [IsIntegral X] [Nonempty U]
  (p : X ⟶ Spec (.of k)) (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
  (i : Z ⟶ X) [IsClosedImmersion i] [CompactSpace Z]
  (comp : Set.range j.base = (Set.range i.base)ᶜ)
local notation "Λ" => ZMod ℓ
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (Λ) f
local notation "E" T:arg => unitSheaf (X := T) ℓ
local notation "H" => ((D j).rightDerived 1).obj (E U)

/-- On a nonempty open of a normal integral scheme the ordinary direct image
of the constant residue sheaf is constant. -/
def denseResidueUnitIso : (D j).obj (E U) ≅ E X := by
  let M := ModuleCat.of (Λ) (ULift.{1} (Λ))
  let c := (etaleModuleInverseImageAdj.{0,0} (Λ) j).unit.app (E X)
  have : IsIso c := lisseOpenUnitIsoInput j _ (ModuleCat.isFG _) _ 
    (Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_constantSheaf _ M
      (Module.Finite.equiv (ULift.moduleEquiv.symm : (Λ) ≃ₗ[Λ] ULift.{1} (Λ))))
  exact (D j).mapIso ((etaleModuleInverseImageConstantIso.{0,0} (Λ) j).app M).symm ≪≫ (asIso c).symm

omit [IsAlgClosed k] [IsNormal X] [IsIntegral X] [Nonempty U] [CompactSpace Z] in
include hi p comp in
private theorem supported_first :
    IsIso ((etaleModuleInverseImageAdj.{0,0} (Λ) i).unit.app (H)) := by
  have hu := hi.map ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
  exact Purity.isIso_unit_rightDerived_directImage_of_isOpenImmersion (Fact.out : ℓ.Prime).pos
    (by simpa only [map_natCast,Int.cast_natCast] using hu) j i comp _ 1 (by decide)

include hi comp in
/-- Removing a smooth stratum of codimension at least two from a smooth
scheme leaves the first direct image of the constant residue sheaf zero. -/
theorem smoothBoundary_firstDirectImage_isZero (d c : ℕ) (hc : 2 ≤ c)
    [SmoothOfRelativeDimension (d+c) p] [SmoothOfRelativeDimension d (i ≫ p)] : IsZero (H) := by
  let B := (I i).obj (H)
  have := supported_first k ℓ hi p j i comp
  let e : H ≅ (D i).obj B := asIso ((etaleModuleInverseImageAdj.{0,0} (Λ) i).unit.app (H))
  obtain ⟨t,inj⟩ := exists_boundaryTransgression ℓ i j comp (E U) (E X) (denseResidueUnitIso ℓ j)
  obtain ⟨γ,pur⟩ := Purity.exists_isPurityClass_of_smooth k ℓ hi X Z p i d c
  have := pur.2 B 2 (by omega)
  have : Subsingleton ((D i).obj B ⟶ H) := (inj B).subsingleton
  apply (IsZero.iff_id_eq_zero _).2
  rw [← e.hom_inv_id,Subsingleton.elim e.inv 0,comp_zero]

include hi comp in
/-- For an arbitrary smooth divisor the first direct image of the constant
residue sheaf embeds in the pushforward of the rank-one boundary sheaf. -/
theorem smoothDivisor_firstDirectImage_mono (d : ℕ)
    [SmoothOfRelativeDimension (d+1) p] [SmoothOfRelativeDimension d (i ≫ p)] :
    ∃ a : H ⟶ (D i).obj (E Z), Mono a := by
  let B := (I i).obj (H)
  have := supported_first k ℓ hi p j i comp
  let e : H ≅ (D i).obj B := asIso ((etaleModuleInverseImageAdj.{0,0} (Λ) i).unit.app (H))
  obtain ⟨t,inj⟩ := exists_boundaryTransgression ℓ i j comp (E U) (E X) (denseResidueUnitIso ℓ j)
  obtain ⟨γ,pur⟩ := Purity.exists_isPurityClass_of_smooth k ℓ hi X Z p i d 1
  obtain ⟨z,hz⟩ := (pur.1 B 0).2 ((Ext.mk₀ e.inv).comp t (zero_add 2))
  obtain ⟨a,rfl⟩ := (Ext.mk₀_bijective _ _).2 z
  change ((Ext.mk₀ a).mapExactFunctor (D i)).comp γ _ = _ at hz
  rw [Ext.mapExactFunctor_mk₀] at hz
  have key {G : EtaleModules.{0,0} (Λ) Z} (x : G ⟶ B) :
      (Ext.mk₀ ((D i).map x ≫ e.inv)).comp t (zero_add 2) =
        (Ext.mk₀ ((D i).map (x ≫ a))).comp γ (zero_add 2) := by
    rw [← Ext.mk₀_comp_mk₀_assoc,← hz,Functor.map_comp,Ext.mk₀_comp_mk₀_assoc]
  have : Mono a := ⟨fun {G} x y eq ↦ by
    apply (D i).map_injective
    apply (cancel_mono e.inv).mp
    apply inj G
    exact (key x).trans (eq ▸ (key y).symm)⟩
  exact ⟨e.hom ≫ (D i).map a,inferInstance⟩

end DimensionGrowth.Fourier
