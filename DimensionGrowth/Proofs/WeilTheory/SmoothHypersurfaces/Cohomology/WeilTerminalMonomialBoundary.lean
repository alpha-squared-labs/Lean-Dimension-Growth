/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.SmoothModels.WeilSmoothBoundaryDivisor
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilStrictTransformCoordinates
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-! The spatial boundary on a terminal monomial chart. The scheme
intersection of the two coordinate faces is computed before restriction
to the good parameter locus or to a Jacobian neighbourhood. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A]

/-- The face of the affine model A/I obtained by imposing an ideal J in
the polynomial coordinates. -/
abbrev terminalFaceImmersion (I J : Ideal A) :
    Spec (.of (A ⧸ (I ⊔ J))) ⟶ Spec (.of (A ⧸ I)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (show I ≤ I ⊔ J from le_sup_left)))

/-- The actual face ideal on an arbitrary open of the affine model. -/
abbrev terminalFaceSheaf (I : Ideal A) (V : (Spec (.of (A ⧸ I))).Opens) (J : Ideal A) :=
  (affineBoundaryIdeal (J.map (Ideal.Quotient.mk I))).comap V.ι

theorem terminalFaceSheaf_sup (I : Ideal A) (V : (Spec (.of (A ⧸ I))).Opens) (J K : Ideal A) :
    terminalFaceSheaf I V (J ⊔ K) = terminalFaceSheaf I V J ⊔ terminalFaceSheaf I V K := by
  unfold terminalFaceSheaf
  rw [← Scheme.IdealSheafData.comap_sup]
  apply congrArg (fun D : (Spec (.of (A ⧸ I))).IdealSheafData ↦ D.comap V.ι)
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.IdealSheafData.ideal_sup,Pi.sup_apply,affineBoundaryIdeal_top,
    affineBoundaryIdeal_top,affineBoundaryIdeal_top,Ideal.map_sup,Ideal.map_sup]

/-- Even on a non-affine open of Spec(A/I), the sheaf-theoretic face
is induced by Spec(A/(I+J)). -/
theorem terminalFaceSheaf_eq_ker (I : Ideal A) (V : (Spec (.of (A ⧸ I))).Opens) (J : Ideal A) :
    terminalFaceSheaf I V J = ((terminalFaceImmersion I J) ∣_ V).ker := by
  let i := terminalFaceImmersion I J
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective (show I ≤ I ⊔ J from le_sup_left))
  have eq : i.ker = affineBoundaryIdeal (J.map (Ideal.Quotient.mk I)) := by
    change (terminalFaceImmersion I J).ker = _
    rw [terminalFaceImmersion,affineBoundaryIdeal_ker,Ideal.Quotient.factor_ker,
      Ideal.map_sup,Ideal.map_quotient_self,bot_sup_eq]
  let sq := isPullback_morphismRestrict i V
  change _ = (i ∣_ V).ker
  rw [← sq.flip.isoPullback_hom_snd,Scheme.Hom.ker_comp_of_isIso,ker_pullback_snd_eq_comap,eq]

/-- Smoothness of the affine quotient face on the open gives smoothness
of the closed immersion of the corresponding ideal sheaf over the base. -/
theorem terminalFaceSheaf_smooth (I : Ideal A) (V : (Spec (.of (A ⧸ I))).Opens)
    {S : Scheme} (f : V.toScheme ⟶ S) (J : Ideal A)
    (sm : Smooth (((terminalFaceImmersion I J) ∣_ V) ≫ f)) :
    Smooth ((terminalFaceSheaf I V J).subschemeι ≫ f) := by
  let i := terminalFaceImmersion I J
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective (show I ≤ I ⊔ J from le_sup_left))
  let j := i ∣_ V
  rw [terminalFaceSheaf_eq_ker]
  change Smooth (j.imageι ≫ f)
  have eq : j.imageι ≫ f = inv j.toImage ≫ j ≫ f := by
    rw [IsIso.eq_inv_comp,Scheme.Hom.toImage_imageι_assoc]
  rw [eq]
  infer_instance

theorem terminalFaceSheaf_axisSupport (I : Ideal A) (V : (Spec (.of (A ⧸ I))).Opens) (x : A) :
    (terminalFaceSheaf I V (Ideal.span {x})).support =
      (V.ι ⁻¹ᵁ PrimeSpectrum.basicOpen (Ideal.Quotient.mk I x)).compl := by
  apply SetLike.coe_injective
  rw [terminalFaceSheaf,Scheme.IdealSheafData.support_comap,Closeds.coe_preimage,
    affineBoundaryIdeal_support,Ideal.map_span,Set.image_singleton,PrimeSpectrum.zeroLocus_span]
  ext y
  change ({Ideal.Quotient.mk I x} : Set _) ⊆ ((V.ι y).asIdeal : Set _) ↔ ¬ Ideal.Quotient.mk I x ∉ (V.ι y).asIdeal
  rw [Set.singleton_subset_iff,not_not]
  rfl

/-- The radical is the intersection of precisely the coordinate ideals
whose exponent is positive. Exponent zero contributes the unit ideal. -/
theorem terminalSpatialRadical (x y : A) (a b : ℕ) :
    (Ideal.span {x^a*y^b}).radical =
      (if a = 0 then ⊤ else (Ideal.span {x}).radical) ⊓
      (if b = 0 then ⊤ else (Ideal.span {y}).radical) := by
  rw [← Ideal.span_singleton_mul_span_singleton,Ideal.radical_mul,
    ← Ideal.span_singleton_pow,← Ideal.span_singleton_pow]
  have topRad : (⊤ : Ideal A).radical = ⊤ := top_unique Ideal.le_radical
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha,hb,Ideal.radical_pow,topRad]

end DimensionGrowth.WeilDeformation
