/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveUniformizerChart
public import TauCeti.AlgebraicGeometry.AffineSpace.Line

/-! Smoothness of geometric normal curves from their local parameters.
The chart at each closed point is an actual étale map to the affine line. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Affine
variable {k B : Type} [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B]
  [Algebra k B] [Algebra.FiniteType k B]

/-- Each closed point admits a principal open neighbourhood whose map to
the geometric ground field is smooth of relative dimension one. -/
theorem exists_smoothCurveBasicOpen (q : Ideal B) [q.IsMaximal]
    [IsDiscreteValuationRing (Localization.AtPrime q)] :
    ∃ s ∉ q, SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away s))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
  obtain ⟨t,ht,nt,gen⟩ := exists_affineUniformizer q
  let : Algebra k[X] B := (aeval (R := k) t).toRingHom.toAlgebra
  have : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq fun c ↦ (aeval_C t c).symm
  have : Algebra.FiniteType k[X] B := Algebra.FiniteType.of_restrictScalars_finiteType k k[X] B
  have : Algebra.FinitePresentation k[X] B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.IsEtaleAt k[X] q := affineUniformizer_etaleAt (k := k) q ht nt gen
  obtain ⟨s,hs,es⟩ := Algebra.exists_etale_of_isEtaleAt (R := k[X]) q
  let A := Localization.Away s
  let v := Spec.map (CommRingCat.ofHom (algebraMap k[X] A))
  let π := Spec.map (CommRingCat.ofHom (algebraMap k k[X]))
  have : Etale v := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr es)
  have eq : Spec.map (CommRingCat.ofHom (algebraMap B A)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k B)) =
      v ≫ π := by
    rw [← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext ((IsScalarTower.algebraMap_eq k B A).symm.trans (IsScalarTower.algebraMap_eq k k[X] A))
  exact ⟨s,hs,eq ▸ inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (v ≫ π))⟩

/-- Smoothness on the whole affine curve follows by covering the maximal
ideals. Every prime is a generization of one of those maximal ideals. -/
theorem affineCurve_smoothOfDVR
    (dvr : ∀ (q : Ideal B) [q.IsMaximal], IsDiscreteValuationRing (Localization.AtPrime q)) :
    SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
  have cover (p : PrimeSpectrum B) : ∃ s ∉ p.asIdeal, SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away s))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
    obtain ⟨q,hq,hpq⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
    have := dvr q
    obtain ⟨s,hs,smooth⟩ := exists_smoothCurveBasicOpen (k := k) q
    exact ⟨s,fun hp ↦ hs (hpq hp),smooth⟩
  choose s hs smooth using cover
  let ι (p : PrimeSpectrum B) := Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (s p))))
  let C : (Spec (.of B)).OpenCover := Scheme.Cover.mkOfCovers (PrimeSpectrum B)
    (fun p ↦ Spec (.of (Localization.Away (s p)))) ι (fun p ↦ ⟨p, by
      change p ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away (s p))))
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (s p)) (s p)]
      exact hs p⟩)
  exact (IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension 1) C).mpr smooth
end Affine

/-- A geometric integral curve with DVRs at its closed points is smooth
of relative dimension one over its specified ground field. -/
theorem geometricCurve_smoothOfDVR {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    [IsIntegral X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (dvr : ∀ x : closedPoints X, IsDiscreteValuationRing (X.presheaf.stalk x.val)) :
    SmoothOfRelativeDimension 1 f := by
  classical
  have chart (x : X) := Scheme.exists_affine_mem_range_and_range_subset (show x ∈ (⊤ : X.Opens) from trivial)
  choose R u hu hx _ using chart
  let C : X.OpenCover := Scheme.Cover.mkOfCovers X (fun x ↦ Spec (R x)) u (fun x ↦ ⟨x,hx x⟩)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension 1) C).mpr
  intro i
  let g := u i ≫ f
  have : Nonempty (Spec (R i)) := ⟨(hx i).choose⟩
  have : IsIntegral (Spec (R i)) := isIntegral_of_isOpenImmersion (u i)
  have : IsDomain (R i) := (Scheme.ΓSpecIso (R i)).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain _
  let : Algebra k (R i) := (Spec.preimage g).hom.toAlgebra
  have eq : Spec.map (CommRingCat.ofHom (algebraMap k (R i))) = g := Spec.map_preimage g
  have : Algebra.FiniteType k (R i) := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp (eq.symm ▸ (inferInstance : LocallyOfFiniteType g)))
  change SmoothOfRelativeDimension 1 g
  rw [← eq]
  apply affineCurve_smoothOfDVR
  intro q hq
  let y : Spec (R i) := ⟨q,hq.isPrime⟩
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have closed : IsClosed {(u i) y} :=
    (u i).closedPoints_subset_preimage_closedPoints (y.isClosed_singleton_iff_isMaximal.mpr hq)
  have := dvr ⟨(u i) y,closed⟩
  let e := (asIso ((u i).stalkMap y)).commRingCatIsoToRingEquiv.trans (StructureSheaf.stalkIso (R i) y).symm.toRingEquiv
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e

/-- The local ring of a normal geometric curve at a closed point is a
one-dimensional Noetherian integrally closed local domain. -/
theorem normalGeometricCurve_closedDVR {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (dim : topologicalKrullDim X = 1)
    (x : closedPoints X) [IsIntegrallyClosed (X.presheaf.stalk x.val)] :
    IsDiscreteValuationRing (X.presheaf.stalk x.val) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have height : Order.coheight x.val = 1 := by
    apply le_antisymm
    · exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim x.val).trans_eq dim
    · rw [Order.one_le_iff_pos, Order.coheight_pos]
      intro max
      exact closedPoint_ne_curveGeneric x dim
        (Specializes.antisymm (max (genericPoint_specializes x.val)) (genericPoint_specializes x.val)).eq
  apply IsDiscreteValuationRing.of_ringKrullDim_eq_one
  rw [ringKrullDim_stalk_eq_coheight,height]
  rfl

/-- Normal integral curves locally of finite type over an algebraically
closed field are smooth of relative dimension one. -/
theorem normalGeometricCurve_smooth {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    [IsIntegral X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (dim : topologicalKrullDim X = 1)
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) : SmoothOfRelativeDimension 1 f := by
  apply geometricCurve_smoothOfDVR f
  intro x
  have := normal x.val
  exact normalGeometricCurve_closedDVR f dim x

end DimensionGrowth.EtaleCompactSections
