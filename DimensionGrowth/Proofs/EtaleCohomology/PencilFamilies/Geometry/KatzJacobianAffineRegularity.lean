/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonJacobianCharts
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzIntrinsicSingularLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! The scheme-theoretic singular locus of an affine presentation lies in
its Jacobian rank-defect locus. No reducedness or dimension hypothesis is needed. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial Matrix
namespace DimensionGrowth.Katz
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [IsAlgClosed k] {n r : ℕ} (gs : Fin r → Poly k n)
local notation "I" => Ideal.span (Set.range gs)
local notation "B" => (Poly k n ⧸ (I))
local notation "D" => Ideal.span (Set.range gs ∪ Set.range (Marmon.jacobianMinor gs))

omit [IsAlgClosed k] in
private theorem maximalMinors_zeroLocus : zeroLocus k (D) = singularCI gs := by
  ext x
  rw [zeroLocus_span]
  change (∀ f ∈ Set.range gs ∪ Set.range (Marmon.jacobianMinor gs), eval x f = 0) ↔ _
  change _ ↔ (∀ j, eval x (gs j) = 0) ∧ (jacobian gs x).rank < r
  simp only [Set.forall_mem_union,Set.forall_mem_range]
  apply and_congr_right
  intro _
  let A := jacobian gs x
  have minor (c : Fin r ↪ Fin n) : eval x (Marmon.jacobianMinor gs c) = (A.transpose.submatrix c id).det := (eval x).map_det _
  simp only [minor]
  constructor
  · intro vanish
    by_contra! full
    have rank : A.rank = r := le_antisymm (by simpa using A.rank_le_card_height) full
    have ind : LinearIndependent k A.row := by
      rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,Matrix.finrank_span_range_row,rank,Fintype.card_fin]
    obtain ⟨c,nz⟩ := exists_row_minor A.transpose ind
    exact nz (vanish c)
  · intro bad c
    by_contra nz
    have le := Matrix.rank_submatrix_le A.transpose c id
    rw [Matrix.rank_of_det_ne_zero nz,Fintype.card_fin,Matrix.rank_transpose] at le
    exact bad.not_ge le

/-- All points outside the maximal minors have regular local rings. Consequently
the dimension of the singular scheme locus is bounded by that of the geometric
Jacobian rank defect of the displayed equations. -/
theorem affinePresentation_singularLocus_dimension :
    topologicalKrullDim (singularLocus (Spec (.of (B)))) ≤ affineDim (singularCI gs) := by
  let π := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I)))
  let c := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (D)))
  have : IsClosedImmersion π := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsClosedImmersion c := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have sub : π '' singularLocus (Spec (.of (B))) ⊆ Set.range c := by
    rintro _ ⟨p,sing,rfl⟩
    change PrimeSpectrum.comap _ p ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (D)))
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]
    apply Ideal.span_le.mpr
    rintro f (⟨i,rfl⟩|⟨b,rfl⟩)
    · change Ideal.Quotient.mk (I) (gs i) ∈ p.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))]
      exact p.asIdeal.zero_mem
    · let u := Ideal.Quotient.mk (I) (Marmon.jacobianMinor gs b)
      change u ∈ p.asIdeal
      by_contra outside
      let A := Localization.Away u
      let j := Spec.algebraMap (B) A
      let str := Spec.algebraMap k A
      have : IsOpenImmersion j := IsOpenImmersion.of_isLocalization u
      have : Smooth str := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
        (RingHom.IsStandardSmoothOfRelativeDimension.isStandardSmooth _ _ (Marmon.jacobianMinor_standardSmooth gs b)).smooth
      have point : p ∈ Set.range j := by
        change p ∈ Set.range (PrimeSpectrum.comap (algebraMap (B) A))
        rw [PrimeSpectrum.localization_away_comap_range A u]
        exact outside
      obtain ⟨x,rfl⟩ := point
      have reg : IsLocallyNoetherian (Spec (.of A)) ∧
          ∀ y : Spec (.of A), IsRegularLocalRing ((Spec (.of A)).presheaf.stalk y) :=
        ((isRegular_tfae (Spec (.of A))).out 1 2).mp (isRegular_of_smooth_over_field str)
      have : IsRegularLocalRing ((Spec (.of A)).presheaf.stalk x) := reg.2 x
      exact sing (IsRegularLocalRing.of_ringEquiv (asIso (j.stalkMap x)).symm.commRingCatIsoToRingEquiv)
  have d := ((π.isClosedEmbedding.isEmbedding.homeomorphImage (singularLocus (Spec (.of (B))))).isHomeomorph.topologicalKrullDim_eq).trans_le
    (topologicalKrullDim_le_of_subset sub)
  rw [← c.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq] at d
  change _ ≤ topologicalKrullDim (PrimeSpectrum (Poly k n ⧸ (D))) at d
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at d
  rw [← maximalMinors_zeroLocus gs,affineDim,vanishingIdeal_zeroLocus_eq_radical,
    ringKrullDim_quotient,PrimeSpectrum.zeroLocus_radical,← ringKrullDim_quotient]
  exact d

end DimensionGrowth.Katz
