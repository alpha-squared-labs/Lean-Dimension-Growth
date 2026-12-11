/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzGeometricHilbertFlat
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilGeometricRegular
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilGroundChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Katz, *Estimates for “Singular” Exponential Sums*, Lemma 9, pp. 883–884.
Flatness of the incidence scheme for intrinsic sections on the geometric
ambient scheme, via the common Hilbert polynomial of its closed fibres. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.Ample
open Stacks.GradedSections Stacks.TensorPowers Stacks.SectionProduct
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The geometric form of Lemma 9, under either (H1) or (H1′) and the
codimension condition (H2). The sections need only exist on X itself. -/
theorem intrinsicTotalProjection_flat_of_codimension_two {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (hf : IsProjectiveMorphism f)
    (A : X.Modules) [IsInvertibleModule X A] (amp : IsAmple X A)
    (m : ℕ) (L : powSections A 1) (G : powSections A m) (H : Γ(natTensorPow A (1 + m), ⊤))
    (geom : IsIntegral X ∨ (AlgebraicGeometry.IsCohenMacaulay X ∧
      ∀ C ∈ irreducibleComponents X, topologicalKrullDim C = topologicalKrullDim X))
    (pos : 0 < topologicalKrullDim X)
    (base : topologicalKrullDim ((nonvanishingLocus _ (globalSection X _ L))ᶜ ∩
      (nonvanishingLocus _ H)ᶜ : Set X) + 1 < topologicalKrullDim X) :
    Flat (intrinsicTotalProjection f A m L G H) := by
  have := isProper_of_isProjectiveMorphism f hf
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  let I := intrinsicTotalIdeal f A m L G H
  let q := intrinsicTotalProjection f A m L G H
  let p := I.subschemeι ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)))
  let M := (Scheme.Modules.pullback p).obj A
  have : IsAffineHom p := intrinsicTotal_ambient_affine f A m L G H
  have hq := intrinsicTotalProjection_projective f A m L G H hf
  have : IsProper q := isProper_of_isProjectiveMorphism q hq
  let A₁ := natTensorPow A 1
  have : IsInvertibleModule X A₁ := isInvertibleModule_natTensorPow A 1
  let e : A₁ ≅ A := eqToIso (Stacks.SectionRingGeometric.natTensorPow_eq_tensorPow
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) A 1) ≪≫ tensorPowModuleOneIso X A
  obtain ⟨P, hP⟩ := projective_intrinsicPencilHilbertPolynomial f hf A
    ((Stacks.RelativeVeryAmple.isAmple_congr A₁ A e).mpr amp) m L G H geom pos base
  let c (t : k) := f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom t)
  choose a sq hχ using pencilGroundMember_polarizedFibre f A m L G H hf
  apply projective_flat_of_closedFibreEuler q hq M (sectionPolarization_ample p A amp) _ a _ sq
    (fun j ↦ memberTwistEuler f A (1 + m) (intrinsicPencilMember A m L G H (c 0)) (j : ℤ))
  intro _ t
  refine ⟨0, fun j _ ↦ ?_⟩
  rw [hχ t j]
  exact_mod_cast (hP (c t) (j : ℤ)).symm.trans (hP (c 0) (j : ℤ))

/-- Katz's incidence projection over the original field. The geometric
hypotheses are tested once on an algebraically closed extension. The
polarization, arbitrary sections and the morphism in the conclusion are over k. -/
theorem intrinsicTotalProjection_flat_of_geometric_codimension_two
    {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (hf : IsProjectiveMorphism f)
    (A : X.Modules) [IsInvertibleModule X A] (amp : IsAmple X A)
    (m : ℕ) (L : powSections A 1) (G : powSections A m) (H : Γ(natTensorPow A (1 + m), ⊤)) :
    let u := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
    let Y := pullback f u
    let a := pullback.fst f u
    (IsIntegral Y ∨ (AlgebraicGeometry.IsCohenMacaulay Y ∧
      ∀ C ∈ irreducibleComponents Y, topologicalKrullDim C = topologicalKrullDim Y)) →
    0 < topologicalKrullDim Y →
    topologicalKrullDim (a.base ⁻¹' ((nonvanishingLocus _ (globalSection X _ L))ᶜ ∩
      (nonvanishingLocus _ H)ᶜ) : Set Y) + 1 < topologicalKrullDim Y →
    Flat (intrinsicTotalProjection f A m L G H) := by
  intro u Y a geom pos base
  let b := pullback.snd f u
  let B := (Scheme.Modules.pullback a).obj A
  let d := 1 + m
  let σ (t : Ω) := pencilFieldMember f A m L G H t
  have := isProper_of_isProjectiveMorphism b (hf.baseChange u)
  have := LocallyOfFiniteType.isLocallyNoetherian b
  obtain ⟨P, hP⟩ := exists_geometricMemberHilbertPolynomial f hf A
  have common (t : Ω) (n : ℤ) :
      (P - P.comp (Polynomial.X - Polynomial.C (d : ℚ))).eval (n : ℚ) =
        (memberTwistEuler b B d (σ t) n : ℚ) := by
    have reg := pencilFieldMember_regular_of_codimension_two f A m L G H hf amp geom pos base t
    exact hP Ω d (σ t) (@pencilTwistsExact_of_regular Y _ (isInvertibleModule_natTensorPow B d) (σ t) reg) n
  let I := intrinsicTotalIdeal f A m L G H
  let q := intrinsicTotalProjection f A m L G H
  let p := I.subschemeι ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)))
  let M := (Scheme.Modules.pullback p).obj A
  have : IsAffineHom p := intrinsicTotal_ambient_affine f A m L G H
  have hq := intrinsicTotalProjection_projective f A m L G H hf
  have := isProper_of_isProjectiveMorphism q hq
  choose i sq hχ using pencilFieldMember_polarizedFibre (K := Ω) f A m L G H hf
  apply projective_flat_of_geometricFibreEuler q hq M (sectionPolarization_ample p A amp) _ i _ sq
    (fun j ↦ memberTwistEuler b B d (σ 0) (j : ℤ))
  intro _ t
  refine ⟨0, fun j _ ↦ ?_⟩
  rw [hχ t j]
  exact_mod_cast (common t (j : ℤ)).symm.trans (common 0 (j : ℤ))

/-- Katz, Lemma 9, with (H1′), positive dimension and (H2) tested over
the original field. Only the integral alternative (H1) is geometric. -/
theorem intrinsicTotalProjection_flat {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (hf : IsProjectiveMorphism f)
    (A : X.Modules) [IsInvertibleModule X A] (amp : IsAmple X A)
    (m : ℕ) (L : powSections A 1) (G : powSections A m) (H : Γ(natTensorPow A (1 + m), ⊤))
    (geom : IsIntegral (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) : Scheme) ∨
      (AlgebraicGeometry.IsCohenMacaulay X ∧
        ∀ C ∈ irreducibleComponents X, topologicalKrullDim C = topologicalKrullDim X))
    (pos : 0 < topologicalKrullDim X)
    (base : topologicalKrullDim ((nonvanishingLocus _ (globalSection X _ L))ᶜ ∩
      (nonvanishingLocus _ H)ᶜ : Set X) + 1 < topologicalKrullDim X) :
    Flat (intrinsicTotalProjection f A m L G H) := by
  let Ω := AlgebraicClosure k
  let u := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  let a := pullback.fst f u
  let b := pullback.snd f u
  have : IsIntegralHom u := IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  obtain ⟨hu, su⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap k Ω))).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have : Flat a := MorphismProperty.pullback_fst _ _ hu
  have : Surjective a := MorphismProperty.pullback_fst _ _ su
  have : IsIntegralHom a := inferInstanceAs (IsIntegralHom (pullback.fst f u))
  have := isProper_of_isProjectiveMorphism b (hf.baseChange u)
  have := LocallyOfFiniteType.isLocallyNoetherian b
  have dim := topologicalKrullDim_eq_of_isIntegralHom_of_surjective a
  apply intrinsicTotalProjection_flat_of_geometric_codimension_two (Ω := Ω) f hf A amp m L G H
  · exact geom.imp_right fun ⟨cm, eqd⟩ ↦
      ⟨isCohenMacaulay_of_flat_integral a cm, component_dim_of_flat_integral_surjective a eqd⟩
  · exact dim ▸ pos
  · have cl := (Stacks.NonvanishingOpen.isOpen_nonvanishingLocus X _ (globalSection X _ L)).isClosed_compl.inter
        (Stacks.NonvanishingOpen.isOpen_nonvanishingLocus X _ H).isClosed_compl
    rw [dim_preimage_closed_of_integral_surjective a _ cl, dim]
    exact base

end DimensionGrowth.Katz
