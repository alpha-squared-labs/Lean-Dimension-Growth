/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiPatternFiltration
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! The reduced affine equation presentation of an admitted pattern
maps to the closure of its support by forgetting the inverse coordinate. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {n : ℕ}
variable (t z : Finset (Poly K n))
abbrev patternIdeal := Ideal.span (↑(patternEquations t z) : Set (Poly K (n+1)))
local notation "I" => patternIdeal t z
local notation "D" => patternChart t z

private theorem point_pattern (sub : z ⊆ t) (y : Vec K (n+1)) (hy : y ∈ zeroLocus K (I)) :
    zeroPattern t (Fin.init y) = z := by
  let φ := Ideal.Quotient.lift (I) (eval y) (fun p hp ↦ hy p hp)
  have on : Fin.init y ∈ (D).carrier := by
    apply (chartMap_point_iff ..).mpr
    refine ⟨φ.comp (patternRingEquiv t z).toRingHom, RingHom.ext fun p ↦ ?_⟩
    change φ (patternRingEquiv t z (chartMap (D) p)) = _
    rw [patternRingEquiv_base]
    exact eval_rename _ y p
  ext p
  constructor
  · intro h
    obtain ⟨ht,hp⟩ := Finset.mem_filter.mp h
    by_contra hz
    exact on.2 p (by simpa [patternChart] using Finset.mem_sdiff.mpr ⟨ht,hz⟩) hp
  · exact fun h ↦ Finset.mem_filter.mpr ⟨sub h,on.1 p (by simpa [patternChart] using h)⟩

variable (S : Set (Vec K n)) [IsAlgClosed K]
variable (sub : z ⊆ t) (admit : ∀ x, zeroPattern t x = z → x ∈ S)

include sub admit in
/-- The pullback of every equation of the ambient closure vanishes
on the reduced bounded presentation, including for an empty stratum. -/
theorem patternProjection_mem_radical {p : Poly K n} (hp : p ∈ vanishingIdeal K S) :
    rename Fin.castSucc p ∈ (I).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
  intro y hy
  change eval y (rename Fin.castSucc p) = 0
  rw [eval_rename]
  exact hp (Fin.init y) (admit _ (point_pattern t z sub y hy))

/-- Projection from the affine equation model after reduction. The
images of the ambient coordinates are the first coordinates. -/
def reducedPatternMap : (Poly K n ⧸ vanishingIdeal K S) →ₐ[K] (Poly K (n+1) ⧸ (I).radical) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K (I).radical).comp (rename Fin.castSucc))
    fun _ hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (patternProjection_mem_radical t z S sub admit hp)

theorem reducedPatternMap_mk (p : Poly K n) :
    reducedPatternMap t z S sub admit (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk (I).radical (rename Fin.castSucc p) := rfl

private theorem reduction_comap_surjective {R : Type} [CommRing R] (J : Ideal R) :
    Function.Surjective (PrimeSpectrum.comap (Ideal.Quotient.factor J.le_radical)) := by
  intro p
  have mem : PrimeSpectrum.comap (Ideal.Quotient.mk J) p ∈
      Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk J.radical)) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker,
      PrimeSpectrum.zeroLocus_radical]
    change ∀ f ∈ J, Ideal.Quotient.mk J f ∈ p.asIdeal
    intro f hf
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
    exact p.asIdeal.zero_mem
  obtain ⟨q,hq⟩ := mem
  exact ⟨q,PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
    (show PrimeSpectrum.comap (Ideal.Quotient.mk J.radical) q = _ from hq)⟩

private def presentationCover := (Ideal.Quotient.factor (I).le_radical).comp (patternRingEquiv t z).toRingHom

omit [IsAlgClosed K] in
private theorem presentationCover_surjective :
    Function.Surjective (PrimeSpectrum.comap (presentationCover t z)) := by
  rw [presentationCover,PrimeSpectrum.comap_comp]
  apply Function.Surjective.comp _ (reduction_comap_surjective _)
  intro p
  exact ⟨PrimeSpectrum.comap (patternRingEquiv t z).symm.toRingHom p,by
    change PrimeSpectrum.comap ((patternRingEquiv t z).symm.toRingHom.comp (patternRingEquiv t z).toRingHom) p = p
    simp⟩

private theorem projection_comp :
    (reducedPatternMap t z S sub admit).toRingHom.comp (Ideal.Quotient.mk (vanishingIdeal K S)) =
      (presentationCover t z).comp (chartMap (D)) := by
  apply RingHom.ext
  intro p
  change _ = Ideal.Quotient.factor (I).le_radical (patternRingEquiv t z (chartMap (D) p))
  rw [patternRingEquiv_base]
  rfl

omit [IsAlgClosed K] in
private theorem chartMap_range (T : Chart K n) :
    Set.range (PrimeSpectrum.comap (chartMap T)) =
      PrimeSpectrum.zeroLocus (chartEquations T : Set _) ∩ PrimeSpectrum.basicOpen T.inequations.prod := by
  let q := Ideal.Quotient.mk (chartEquations T)
  let l := algebraMap (Poly K n ⧸ chartEquations T) (chartRing T)
  have closed : Set.range (PrimeSpectrum.comap q) = PrimeSpectrum.zeroLocus (chartEquations T : Set _) := by
    rw [range_comap_of_surjective _ q Ideal.Quotient.mk_surjective,Ideal.mk_ker]
  have op : Set.range (PrimeSpectrum.comap l) = PrimeSpectrum.comap q ⁻¹' PrimeSpectrum.basicOpen T.inequations.prod :=
    PrimeSpectrum.localization_away_comap_range _ _
  rw [chartMap,PrimeSpectrum.comap_comp,Set.range_comp,op,Set.image_preimage_eq_range_inter,closed]

/-- On the whole spectrum of the ambient closure, the image is
precisely the prescribed vanishing profile. -/
theorem reducedPatternMap_range :
    Set.range (PrimeSpectrum.comap (reducedPatternMap t z S sub admit).toRingHom) =
      {p | primePattern S t p = z} := by
  let q := Ideal.Quotient.mk (vanishingIdeal K S)
  let j := (reducedPatternMap t z S sub admit).toRingHom
  have absolute : Set.range (PrimeSpectrum.comap q ∘ PrimeSpectrum.comap j) =
      Set.range (PrimeSpectrum.comap (chartMap (D))) := by
    rw [← PrimeSpectrum.comap_comp,projection_comp,PrimeSpectrum.comap_comp,Set.range_comp,
      Set.range_eq_univ.mpr (presentationCover_surjective t z),Set.image_univ]
  have relative : Set.range (PrimeSpectrum.comap j) =
      PrimeSpectrum.comap q ⁻¹' Set.range (PrimeSpectrum.comap (chartMap (D))) := by
    rw [← absolute,Set.range_comp,Set.preimage_image_eq _ (PrimeSpectrum.comap_injective_of_surjective q Ideal.Quotient.mk_surjective)]
  rw [relative,chartMap_range]
  ext p
  change ((chartEquations (D) ≤ (PrimeSpectrum.comap q p).asIdeal) ∧
    q (D).inequations.prod ∉ p.asIdeal) ↔ primePattern S t p = z
  rw [Ideal.span_le]
  have product : (D).inequations.prod = ∏ g ∈ t \ z, g := Finset.prod_toList _
  rw [product,map_prod, p.isPrime.prod_mem_iff]
  constructor
  · rintro ⟨zero,nz⟩
    ext g
    change (g ∈ t.filter _) ↔ g ∈ z
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨ht,hg⟩
      by_contra hz
      exact nz ⟨g,Finset.mem_sdiff.mpr ⟨ht,hz⟩,hg⟩
    · exact fun hz ↦ ⟨sub hz,zero (by simpa [patternChart] using hz)⟩
  · intro eq
    constructor
    · intro g hg
      have hz : g ∈ z := by simpa [patternChart] using hg
      exact (Finset.mem_filter.mp (show g ∈ primePattern S t p from eq ▸ hz)).2
    · rintro ⟨g,hg,van⟩
      exact (Finset.mem_sdiff.mp hg).2 (eq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hg).1,van⟩)

/-- The reduced presentation is a locally closed immersion into the
ambient closure, even if the original equations define a thickening. -/
instance reducedPatternMap_isImmersion :
    IsImmersion (Spec.map (CommRingCat.ofHom (reducedPatternMap t z S sub admit).toRingHom)) := by
  let j := Spec.map (CommRingCat.ofHom (reducedPatternMap t z S sub admit).toRingHom)
  let g := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (vanishingIdeal K S)))
  let c := Spec.map (CommRingCat.ofHom (presentationCover t z))
  let l := Spec.algebraMap (Poly K n ⧸ chartEquations (D)) (chartRing (D))
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (chartEquations (D))))
  have : IsClosedImmersion c := IsClosedImmersion.spec_of_surjective _
    ((Ideal.Quotient.factor_surjective (I).le_radical).comp (patternRingEquiv t z).surjective)
  have : IsOpenImmersion l := Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of _) _
  have : IsClosedImmersion q := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have fac : j ≫ g = c ≫ l ≫ q := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _ ≫ Spec.map _
    simp only [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (projection_comp t z S sub admit))
  have : IsImmersion (j ≫ g) := fac ▸ inferInstance
  exact IsImmersion.of_comp j g

end DimensionGrowth.BettiPhaseGraph
