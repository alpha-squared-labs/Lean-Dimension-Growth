/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseResidueFiniteness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.ExtOfComplementDirectImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.RelativeCurvePuritySupport
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.AcyclicTwoExtension

/-! The degree-one boundary sheaf is detected by its canonical
transgression into Ext². Only the first two degrees of an injective
resolution enter the injection. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

private theorem connecting_injective₀ {C : Type*} [Category C] [Abelian C] [HasExt.{1} C]
    {S : ShortComplex C} (hS : S.ShortExact) (P : C)
    (h : Subsingleton (Ext.{1} P S.X₂ 0)) :
    Function.Injective (fun a : Ext.{1} P S.X₃ 0 ↦ a.comp hS.extClass (rfl : 0 + 1 = 1)) := by
  intro x y eq
  have hxy : (x-y).comp hS.extClass (rfl : 0+1=1) = 0 := by
    rw [sub_eq_add_neg,Ext.add_comp,Ext.neg_comp]
    exact add_neg_eq_zero.mpr eq
  obtain ⟨z,hz⟩ := Ext.covariant_sequence_exact₃ P hS (x-y) rfl hxy
  rw [Subsingleton.elim z 0,Ext.zero_comp] at hz
  exact sub_eq_zero.mp hz.symm

private theorem injective_comp_complexTwoExtension {C : Type*} [Category C] [Abelian C] [HasExt.{1} C]
    (K : CochainComplex C ℕ) (P : C) (h₀ : ∀ n, Subsingleton (Ext.{1} P (K.X 0) n))
    (h₁ : Subsingleton (Ext.{1} P (K.X 1) 0)) :
    Function.Injective (fun x : Ext.{1} P (K.homology 1) 0 ↦
      x.comp (Ext.complexTwoExtensionClass K) (rfl : 0+2=2)) := by
  have hc : Subsingleton (Ext.{1} P (K.cycles 1) 0) :=
    (Ext.postcomp_mk₀_injective_of_mono P (K.iCycles 1)).subsingleton
  let L := Ext.twoExtensionLeft_shortExact _ _ _ (Ext.exact_iCycles_zero_toCycles K)
  let R := Ext.twoExtensionRight_shortExact _ _ _ (Ext.exact_toCycles_homologyπ K)
  have eq : (fun a : Ext.{1} P (K.homology 1) 0 ↦
        a.comp (Ext.complexTwoExtensionClass K) (rfl : 0 + 2 = 2)) =
      (fun b : Ext.{1} P (Limits.image (K.toCycles 0 1)) 1 ↦ b.comp L.extClass (rfl : 1+1=2)) ∘
        (fun a : Ext.{1} P (K.homology 1) 0 ↦ a.comp R.extClass (rfl : 0+1=1)) := by
    funext a
    exact (Ext.comp_assoc a R.extClass L.extClass (rfl : 0+1=1) (rfl : 1+1=2) (rfl : 0+1+1=2)).symm
  rw [eq]
  exact (Ext.bijective_comp_extClass_of_subsingleton L P h₀ (rfl : 1+1=2)).1.comp
    (connecting_injective₀ R P hc)

variable (N : ℕ) {Z U X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  (j : U ⟶ X) [IsOpenImmersion j] (comp : Set.range j.base = (Set.range i.base)ᶜ)
local notation "Λ" => ZMod N
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (Λ) f

omit [IsClosedImmersion i] in
include comp in
/-- The canonical transgression out of R¹j_* is injective on Hom from
every sheaf supported on the boundary, for arbitrary boundary monodromy. -/
theorem exists_boundaryTransgression (F : EtaleModules.{0,0} (Λ) U) (A : EtaleModules.{0,0} (Λ) X)
    (e₀ : (D j).obj F ≅ A) :
    ∃ t : Ext.{1} (((D j).rightDerived 1).obj F) A 2,
      ∀ G : EtaleModules.{0,0} (Λ) Z, Function.Injective (fun f : (D i).obj G ⟶ ((D j).rightDerived 1).obj F ↦
        (Ext.mk₀ f).comp t (zero_add 2)) := by
  let B := injectiveResolution F
  let K := ((D j).mapHomologicalComplex (ComplexShape.up ℕ)).obj B.cocomplex
  have dz : K.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := by
    rw [CochainComplex.prev_nat_zero]
    exact K.shape _ _ (by simp)
  let ez : K.cycles 0 ≅ A := K.isoHomologyπ _ 0 rfl dz ≪≫ (B.isoRightDerivedObj (D j) 0).symm ≪≫
    (D j).rightDerivedZeroIsoSelf.app F ≪≫ e₀
  let eh := B.isoRightDerivedObj (D j) 1
  let t := (Ext.complexTwoExtensionClass K).comp (Ext.mk₀ ez.hom) (add_zero 2)
  refine ⟨(Ext.mk₀ eh.hom).comp t (zero_add 2),fun G ↦ ?_⟩
  have hs (q n : ℕ) : Subsingleton (Ext.{1} ((D i).obj G) (K.X q) n) :=
    subsingleton_ext_etaleModuleDirectImage_of_injective (Λ) i j comp G (B.cocomplex.X q) n
  have inj := injective_comp_complexTwoExtension K ((D i).obj G) (hs 0) (hs 1 0)
  intro f g eq
  apply (cancel_mono eh.hom).mp
  apply (Ext.mk₀_bijective _ _).1
  apply inj
  apply (bijective_comp_mk₀_iso ez 2).1
  simpa only [t,Ext.mk₀_comp_mk₀_assoc,Ext.comp_assoc_of_second_deg_zero,
    Ext.comp_assoc_of_third_deg_zero,Ext.mk₀_comp_mk₀] using eq

end DimensionGrowth.Fourier
