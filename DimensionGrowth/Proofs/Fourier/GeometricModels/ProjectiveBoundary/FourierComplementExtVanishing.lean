/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseHigherTransgression
import all DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseHigherTransgression

/-! Vanishing of the ordinary higher direct images of an open complement
detects the vanishing half of purity for every sheaf supported on its
closed complement. No hypothesis on the field or an orientation is used. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Ordinary direct-image vanishing in positive degrees strictly below
q implies Ext vanishing in degree q from any closed-supported source to
the ordinary direct image. This includes q = 0 and q = 1. -/
theorem closedSupport_ext_of_complement_images (N : ℕ) {X Z U : Scheme.{0}}
    (i : Z ⟶ X) (j : U ⟶ X) [IsOpenImmersion j] (comp : Set.range j.base = (Set.range i.base)ᶜ)
    (F : EtaleModules.{0,0} (ZMod N) U) (G : EtaleModules.{0,0} (ZMod N) Z) (q : ℕ)
    (low : ∀ b : ℕ, 0 < b → b < q → IsZero (((etaleModuleDirectImage.{0,0} (ZMod N) j).rightDerived b).obj F)) :
    Subsingleton (Ext.{1} ((etaleModuleDirectImage.{0,0} (ZMod N) i).obj G)
      ((etaleModuleDirectImage.{0,0} (ZMod N) j).obj F) q) := by
  let D := etaleModuleDirectImage.{0,0} (ZMod N) j
  let P := (etaleModuleDirectImage.{0,0} (ZMod N) i).obj G
  let B := injectiveResolution F
  let K := (D.mapHomologicalComplex (ComplexShape.up ℕ)).obj B.cocomplex
  have dz : K.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := by
    rw [CochainComplex.prev_nat_zero]
    exact K.shape _ _ (by simp)
  let e := K.isoHomologyπ _ 0 rfl dz ≪≫ (B.isoRightDerivedObj D 0).symm ≪≫ D.rightDerivedZeroIsoSelf.app F
  have acyc (j r : ℕ) : Subsingleton (Ext.{1} P (K.X j) r) :=
    subsingleton_ext_etaleModuleDirectImage_of_injective _ i _ comp G (B.cocomplex.X j) r
  apply Stacks.CohomologyVanishing.subsingleton_ext_of_iso_target e q
  cases q with
  | zero =>
    have := acyc 0 0
    exact (Ext.postcomp_mk₀_injective_of_mono P (K.iCycles 0)).subsingleton
  | succ n =>
    obtain ⟨_,bij⟩ := cyclesShift K n (fun b pos le ↦
      (low b pos (by omega)).of_iso (B.isoRightDerivedObj D b).symm)
    let S := Ext.twoExtensionLeft_shortExact _ _ _ (Ext.cyclesShortComplex_exact K n)
    have : Subsingleton (Ext.{1} P (Limits.image (K.toCycles n (n+1))) 0) := by
      have := acyc (n+1) 0
      exact (Ext.postcomp_mk₀_injective_of_mono P
        (Limits.image.ι (K.toCycles n (n+1)) ≫ K.iCycles (n+1))).subsingleton
    have : Subsingleton (Ext.{1} P (K.cycles n) 1) :=
      (Ext.bijective_comp_extClass_of_subsingleton S P (acyc n) (rfl : 0+1=1)).2.subsingleton
    exact (bij P acyc 1 (n+1) (by omega)).2.subsingleton

end DimensionGrowth.Fourier
