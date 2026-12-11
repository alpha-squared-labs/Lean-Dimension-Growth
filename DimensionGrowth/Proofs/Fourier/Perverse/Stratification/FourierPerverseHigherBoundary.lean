/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseSmoothBoundary
public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseHigherTransgression
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.GlobalPurity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.RelativeCurvePuritySupport

/-! Higher ordinary direct images across a smooth boundary, up to the
purity degree. -/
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
local notation "H" q:arg => ((D j).rightDerived q).obj (E U)

omit [IsAlgClosed k] [IsNormal X] [IsIntegral X] [Nonempty U] [CompactSpace Z] in
include hi p comp in
private def supportedHigherIso (q : ℕ) (pos : 0 < q) : H q ≅ (D i).obj ((I i).obj (H q)) := by
  have hu := hi.map ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
  have := Purity.isIso_unit_rightDerived_directImage_of_isOpenImmersion (Fact.out : ℓ.Prime).pos
    (by simpa only [map_natCast,Int.cast_natCast] using hu) j i comp (E U) q pos
  exact asIso ((etaleModuleInverseImageAdj.{0,0} (Λ) i).unit.app (H q))

omit [IsNormal X] [IsIntegral X] [CompactSpace Z] in
private theorem purity_comp_bijective {t a b : ℕ} (eq : a+t=b)
    {γ : Ext.{1} ((D i).obj (E Z)) (E X) t} (pur : IsPurityClass i (E X) γ)
    (G : EtaleModules.{0,0} (Λ) Z) : Function.Bijective
      (fun y : Ext.{1} ((D i).obj G) ((D i).obj (E Z)) a ↦ y.comp γ eq) := by
  subst b
  apply (Function.Bijective.of_comp_iff _ (bijective_mapExtAddHom_etaleModuleDirectImage_closedImmersion
    (Λ) i G (E Z) a)).mp
  exact pur.1 G a

include hi comp in
/-- The ordinary direct images of the constant mod-ℓ sheaf across a smooth
codimension-c boundary vanish in every positive degree strictly below 2c−1. -/
theorem smoothBoundary_higherDirectImage_isZero (d c q : ℕ) (pos : 0 < q) (below : q+1 < 2*c)
    [SmoothOfRelativeDimension (d+c) p] [SmoothOfRelativeDimension d (i ≫ p)] : IsZero (H q) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    let B := (I i).obj (H (n+1))
    let e := supportedHigherIso k ℓ hi p j i comp (n+1) pos
    obtain ⟨t,inj⟩ := exists_higherBoundaryTransgression ℓ i j comp (E U) (E X) (denseResidueUnitIso ℓ j)
      n (fun b bp bh ↦ ih b (by omega) bp (by omega))
    obtain ⟨γ,pur⟩ := Purity.exists_isPurityClass_of_smooth k ℓ hi X Z p i d c
    have := pur.2 B (n+2) below
    have : Subsingleton ((D i).obj B ⟶ H (n+1)) := (inj B).1.subsingleton
    apply (IsZero.iff_id_eq_zero _).2
    rw [← e.hom_inv_id,Subsingleton.elim e.inv 0,comp_zero]

include hi comp in
/-- In the critical degree, the direct image is the closed direct image of
the rank-one residue sheaf. Every subsequent ordinary direct image vanishes. -/
theorem smoothBoundary_higherDirectImage_purity (d c q : ℕ) (pos : 0 < q) (crit : q+1=2*c)
    [SmoothOfRelativeDimension (d+c) p] [SmoothOfRelativeDimension d (i ≫ p)] :
    Nonempty (H q ≅ (D i).obj (E Z)) ∧ ∀ b, q < b → IsZero (H b) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let B := (I i).obj (H (n+1))
  let e := supportedHigherIso k ℓ hi p j i comp (n+1) pos
  have purity : ∃ γ : Ext.{1} ((D i).obj (E Z)) (E X) (n+2), IsPurityClass i (E X) γ := by
    rw [crit]
    exact Purity.exists_isPurityClass_of_smooth k ℓ hi X Z p i d c
  obtain ⟨γ,pur⟩ := purity
  obtain ⟨t,bij,van⟩ := exists_higherBoundaryTransgression_withVanishing ℓ i j comp (E U) (E X)
    (denseResidueUnitIso ℓ j) n (fun b bp bh ↦ smoothBoundary_higherDirectImage_isZero
      k ℓ hi p j i comp d c b bp (by omega))
  have pb (G : EtaleModules.{0,0} (Λ) Z) : Function.Bijective
      (fun f : (D i).obj G ⟶ (D i).obj (E Z) ↦ (Ext.mk₀ f).comp γ (zero_add _)) :=
    (purity_comp_bijective ℓ i (zero_add _) pur G).comp (Ext.mk₀_bijective _ _)
  obtain ⟨v,hv⟩ := (bij (E Z)).2 γ
  obtain ⟨u,hu⟩ := (pb B).2 ((Ext.mk₀ e.inv).comp t (zero_add _))
  change (Ext.mk₀ v).comp t _ = γ at hv
  change (Ext.mk₀ u).comp γ _ = _ at hu
  let iso : H (n+1) ≅ (D i).obj (E Z) := by
    refine ⟨e.hom ≫ u,v,?_,?_⟩
    · apply (cancel_epi e.inv).mp
      simp only [Category.assoc,e.inv_hom_id_assoc,Category.comp_id]
      apply (bij B).1
      change (Ext.mk₀ (u ≫ v)).comp t _ = _
      rw [← Ext.mk₀_comp_mk₀_assoc,hv,hu]
    · apply (pb (E Z)).1
      change (Ext.mk₀ (v ≫ e.hom ≫ u)).comp γ _ = (Ext.mk₀ (𝟙 _)).comp γ _
      rw [← Ext.mk₀_comp_mk₀_assoc,← Ext.mk₀_comp_mk₀_assoc,hu,Ext.mk₀_comp_mk₀_assoc,
        Ext.mk₀_comp_mk₀_assoc,Category.assoc,e.hom_inv_id,Category.comp_id,hv,Ext.mk₀_id_comp]
  refine ⟨⟨iso⟩,van ?_ (fun b hi' ↦ ⟨_,⟨(supportedHigherIso k ℓ hi p j i comp b (by omega)).symm⟩⟩)⟩
  intro G a
  have src := bijective_comp_mk₀_iso (P := (D i).obj G) iso.symm a
  apply (Function.Bijective.of_comp_iff _ src).mp
  have fact : (Ext.mk₀ iso.symm.hom).comp t (zero_add _) = γ := hv
  simpa only [Function.comp_def,Ext.comp_assoc_of_second_deg_zero,fact] using
    (purity_comp_bijective ℓ i (rfl : a+(n+2)=a+(n+2)) pur G)

end DimensionGrowth.Fourier
