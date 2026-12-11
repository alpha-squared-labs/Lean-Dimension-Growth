/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootQuotientSmooth
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.SmoothModels.WeilReducedBoundaryRestriction
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-! Comparing the explicit smooth two-equation model with the reduced
spatial boundary scheme on the coefficient open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem smoothReducedModel {X Y S : Scheme} (U : Y.Opens) (f : Y ⟶ S) (i : X ⟶ Y)
    [IsClosedImmersion i] [IsReduced X] (range : Set.range i = (U.compl : Set Y)) (sm : Smooth (i ≫ f)) :
    Smooth ((Scheme.IdealSheafData.vanishingIdeal U.compl).subschemeι ≫ f) := by
  have : IsReduced i.ker.subscheme := ObjectProperty.prop_of_iso (P:=fun X : Scheme ↦ IsReduced X) (asIso i.toImage) inferInstance
  have support : i.ker.support = U.compl := by
    apply SetLike.coe_injective
    rw [Scheme.Hom.support_ker,range,U.compl.isClosed.closure_eq]
  have kerEq := Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme i.ker U.compl support
  rw [←kerEq]
  change Smooth (i.imageι ≫ f)
  have eq : i.imageι ≫ f = inv i.toImage ≫ i ≫ f := by rw [IsIso.eq_inv_comp,Scheme.Hom.toImage_imageι_assoc]
  rw [eq]
  infer_instance

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [IsReduced R]

/-- Restrict the two explicit smooth models to the base open. The
reduced induced scheme on the closed complement is the restricted
second quotient, since its source is smooth over a reduced scheme. -/
theorem finiteRootReducedSmoothOfQuotients (G z : A) (B : (Spec (.of R)).Opens) :
    let I := Ideal.span {G}
    let J := Ideal.span {G,z}
    let h := Spec.algebraMap R (A ⧸ I)
    let g := Spec.algebraMap R (A ⧸ J)
    let V := h ⁻¹ᵁ B
    let U := V.ι ⁻¹ᵁ PrimeSpectrum.basicOpen (Ideal.Quotient.mk I z)
    Smooth ((g ⁻¹ᵁ B).ι ≫ g) →
      Smooth ((Scheme.IdealSheafData.vanishingIdeal U.compl).subschemeι ≫ V.ι ≫ h) := by
  intro I J h g V U smooth
  have le : I ≤ J := by change Ideal.span {G} ≤ Ideal.span {G,z}; rw [Ideal.span_insert G]; exact le_sup_left
  let φ := Ideal.Quotient.factor le
  let i := Spec.map (CommRingCat.ofHom φ)
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective le)
  have eq : i ≫ h = g := by
    rw [← Spec.map_comp]
    rfl
  have pre : i ⁻¹ᵁ V = g ⁻¹ᵁ B := by change i ⁻¹ᵁ h ⁻¹ᵁ B = _; rw [←Scheme.Hom.comp_preimage,eq]
  let t := i ∣_ V
  have sm : Smooth (t ≫ V.ι ≫ h) := by
    rw [←Category.assoc,show t ≫ V.ι = _ from morphismRestrict_ι i V,Category.assoc,eq]
    rw [pre]
    exact smooth
  have : IsReduced (Spec (.of R)) := (affine_isReduced_iff _).mpr inferInstance
  have : IsReduced (i ⁻¹ᵁ V).toScheme := isReduced_of_smooth (t ≫ V.ι ≫ h)
  apply smoothReducedModel U (V.ι ≫ h) t _ sm
  have hker : RingHom.ker φ = Ideal.span {Ideal.Quotient.mk I z} := by
    rw [Ideal.Quotient.factor_ker]
    change (Ideal.span {G,z}).map (Ideal.Quotient.mk I) = _
    rw [Ideal.span_insert,Ideal.map_sup,show (Ideal.span {G}).map (Ideal.Quotient.mk I) = ⊥ from Ideal.map_quotient_self I,
      bot_sup_eq,Ideal.map_span,Set.image_singleton]
  let openZ : (Spec (.of (A ⧸ I))).Opens := PrimeSpectrum.basicOpen (Ideal.Quotient.mk I z)
  have full : Set.range i = (openZ : Set (Spec (.of (A ⧸ I))))ᶜ := by
    change Set.range (PrimeSpectrum.comap φ) = _
    rw [range_comap_of_surjective _ _ (Ideal.Quotient.factor_surjective le)]
    change PrimeSpectrum.zeroLocus ((RingHom.ker φ) : Set (A ⧸ I)) = _
    rw [hker,PrimeSpectrum.zeroLocus_span]
    ext x; exact (Set.singleton_subset_iff).trans (not_not.symm)
  change Set.range (i ∣_ V).base = _
  rw [show ((i ∣_ V).base : _ → _) = (V : Set _).restrictPreimage i from morphismRestrict_base i V,
    Set.range_restrictPreimage,full]
  rfl

end DimensionGrowth.WeilDeformation
