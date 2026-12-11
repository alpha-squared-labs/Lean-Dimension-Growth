/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundaryCoordinateAtlas
public import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap

/-! Affine equations for the strict transform of a marked boundary divisor
in the actual Rees blowup. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Blowup
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A]

abbrev affineBoundaryIdeal (I : Ideal A) : (Spec (.of A)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)

theorem affineBoundaryIdeal_top (I : Ideal A) :
    (affineBoundaryIdeal I).ideal ⟨⊤,isAffineOpen_top _⟩ = I.map (Scheme.ΓSpecIso (.of A)).inv.hom :=
  Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply _

theorem affineBoundaryIdeal_support (I : Ideal A) :
    ((affineBoundaryIdeal I).support : Set (Spec (.of A))) = PrimeSpectrum.zeroLocus (I : Set A) := by
  rw [affineBoundaryIdeal,Scheme.IdealSheafData.coe_support_ofIdealTop,Spec_zeroLocus,← Ideal.coe_comap,
    Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso _)]

theorem affineBoundaryIdeal_ker {B : Type} [CommRing B] (φ : A →+* B) :
    (Spec.map (CommRingCat.ofHom φ)).ker = affineBoundaryIdeal (RingHom.ker φ) := by
  rw [Scheme.ker_of_isAffine,ker_appTop_Spec_map]; rfl

theorem affineBoundaryIdeal_pull {B : Type} [CommRing B] (φ : A →+* B) (J : Ideal A) :
    (affineBoundaryIdeal J).comap (Spec.map (CommRingCat.ofHom φ)) = affineBoundaryIdeal (J.map φ) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Stacks.IdealSheaf.ideal_comap_top_of_isAffine]
  simp only [affineBoundaryIdeal_top,Ideal.map_map]
  apply congrArg (fun f : A →+* _ ↦ J.map f)
  exact congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm

/-- On a flat affine chart where the exceptional divisor is cut out by
the prime parameter x and the total transform is cut out by xⁿf,
the inverse image of the global strict transform is the ideal of f. -/
theorem strictBoundaryAffineChart [IsDomain A] {X : Scheme.{0}} [IsNoetherian X] (D I : X.IdealSheafData)
    (s : Spec (.of A) ⟶ Stacks.Blowup.blowUp I) [Flat s] (x f : A) (n : ℕ) (prime : Prime x) (nd : ¬ x ∣ f)
    (total : D.comap (s ≫ Stacks.Blowup.blowUpToBase I) = affineBoundaryIdeal (Ideal.span {x^n*f}))
    (exc : (Stacks.Blowup.exceptionalIdeal I).comap s = affineBoundaryIdeal (Ideal.span {x})) :
    (strictBoundaryIdeal D I).comap s = affineBoundaryIdeal (Ideal.span {f}) := by
  let J := Ideal.span {x^n*f}
  let π := Ideal.Quotient.mk J
  let B := A ⧸ J
  let j := Spec.map (CommRingCat.ofHom π)
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let U : (Spec (.of B)).Opens := PrimeSpectrum.basicOpen (π x)
  have tot : D.comap (s ≫ Stacks.Blowup.blowUpToBase I) = j.ker := by
    rw [total,affineBoundaryIdeal_ker,Ideal.mk_ker]
  have openEq (z : Spec (.of B)) : z ∈ U ↔ s (j z) ∉ (Stacks.Blowup.exceptionalIdeal I).support := by
    have eq := congrArg (fun H : (Spec (.of A)).IdealSheafData ↦ (H.support : Set (Spec (.of A)))) exc
    rw [Scheme.IdealSheafData.support_comap,affineBoundaryIdeal_support,PrimeSpectrum.zeroLocus_span] at eq
    change π x ∉ z.asIdeal ↔ j z ∉ s ⁻¹' ((Stacks.Blowup.exceptionalIdeal I).support : Set _)
    rw [show s ⁻¹' ((Stacks.Blowup.exceptionalIdeal I).support : Set _) = _ from eq]
    change π x ∉ z.asIdeal ↔ ¬ ({x} : Set A) ⊆ ((j z).asIdeal : Set A)
    rw [Set.singleton_subset_iff]
    rfl
  rw [strictBoundaryFlatChart D I s j tot U openEq]
  let γ := basicOpenIsoSpecAway (R := .of B) (π x)
  let loc := algebraMap B (Localization.Away (π x))
  have eq : γ.hom ≫ Spec.map (CommRingCat.ofHom loc) = U.ι := basicOpenIsoSpecAway_hom_SpecMap _
  rw [← eq,Category.assoc,Scheme.Hom.ker_comp_of_isIso]
  change (Spec.map (CommRingCat.ofHom loc) ≫ Spec.map (CommRingCat.ofHom π)).ker = _
  rw [← Spec.map_comp]
  change (Spec.map (CommRingCat.ofHom (loc.comp π))).ker = _
  rw [affineBoundaryIdeal_ker,show RingHom.ker (loc.comp π) = _ from removeExceptionalPower x f n prime nd]

end DimensionGrowth.WeilDeformation
