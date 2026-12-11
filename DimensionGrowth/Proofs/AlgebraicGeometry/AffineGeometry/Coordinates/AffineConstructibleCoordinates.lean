/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveMarkedIdealIncidence
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
import Mathlib.RingTheory.Jacobson.Ring

/-! Rational coordinates of constructible subsets of affine parameter schemes.
A presentation is retained in the output, including the equations for its kernel. -/

@[expose] public noncomputable section
open MvPolynomial Topology
namespace DimensionGrowth

open CurveMarkedIdeal
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {n : ℕ}

/-- The coordinates of a rational point in a specified affine presentation. -/
def affinePresentationCoordinates (π : Poly k n →ₐ[k] A) (e : A →ₐ[k] k) : Vec k n :=
  fun i ↦ e (π (X i))

private theorem comp_presentation (π : Poly k n →ₐ[k] A) (e : A →ₐ[k] k) :
    e.comp π = aeval (affinePresentationCoordinates π e) := by ext; simp [affinePresentationCoordinates]

theorem affinePresentationCoordinates_injective (π : Poly k n →ₐ[k] A) (onto : Function.Surjective π) :
    Function.Injective (affinePresentationCoordinates π) := by
  intro x y same
  have eq : x.comp π = y.comp π := by rw [comp_presentation, same, ← comp_presentation]
  ext a
  obtain ⟨g, rfl⟩ := onto a
  exact DFunLike.congr_fun eq g

/-- Scalar solutions with the specified spectral condition, in original coordinates. -/
def affineConstructibleCoordinates (π : Poly k n →ₐ[k] A) (W : Set (PrimeSpectrum A)) : Set (Vec k n) :=
  affinePresentationCoordinates π '' {e | parameterPoint e ∈ W}

theorem mem_affineConstructibleCoordinates (π : Poly k n →ₐ[k] A) (onto : Function.Surjective π)
    (W : Set (PrimeSpectrum A)) (e : A →ₐ[k] k) :
    affinePresentationCoordinates π e ∈ affineConstructibleCoordinates π W ↔ parameterPoint e ∈ W :=
  (affinePresentationCoordinates_injective π onto).mem_set_image

private theorem affineSpace_spectral_complexity (W : Set (PrimeSpectrum (Poly k n)))
    (cons : IsConstructible W) :
    ∃ b, complexity {x : Vec k n | parameterPoint (aeval x) ∈ W} b := by
  classical
  obtain ⟨T, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr cons
  let chart (D : PrimeSpectrum.BasicConstructibleSetData (Poly k n)) : Chart k n :=
    ⟨List.ofFn D.g, [D.f]⟩
  have mem (D : PrimeSpectrum.BasicConstructibleSetData (Poly k n)) (x : Vec k n) :
      parameterPoint (aeval x) ∈ D.toSet ↔ x ∈ (chart D).carrier := by
    simp only [PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus,
      Set.range_subset_iff, Set.singleton_subset_iff]
    simp [parameterPoint, chart, Chart.carrier, RingHom.mem_ker]
  let L := T.toList.map chart
  let b := n + L.length + L.toFinset.sup (fun U ↦ U.exists_bound.choose)
  refine ⟨b, by dsimp [b]; omega, L, by dsimp [b]; omega, ?_, ?_⟩
  · intro U hU
    have le : U.exists_bound.choose ≤ b :=
      (Finset.le_sup (f := fun C : Chart k n ↦ C.exists_bound.choose) (List.mem_toFinset.mpr hU)).trans
        (Nat.le_add_left ..)
    exact ⟨U.exists_bound.choose_spec.1.trans le, fun g hg ↦ (U.exists_bound.choose_spec.2 g hg).trans le⟩
  · ext x
    simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, L,
      List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨D, hD, belongs⟩
      exact ⟨chart D, ⟨D, hD, rfl⟩, (mem D x).mp belongs⟩
    · rintro ⟨_, ⟨D, hD, rfl⟩, belongs⟩
      exact ⟨D, hD, (mem D x).mpr belongs⟩

/-- A constructible subset of the affine spectrum gives bounded-complexity
coordinates for its rational points in any supplied closed affine embedding.
This works over every field, including non-algebraically-closed fields. -/
theorem affineConstructibleCoordinates_complexity (π : Poly k n →ₐ[k] A) (onto : Function.Surjective π)
    (W : Set (PrimeSpectrum A)) (cons : IsConstructible W) :
    ∃ b, complexity (affineConstructibleCoordinates π W) b := by
  have embed := PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ π.toRingHom onto
  have img : IsConstructible (PrimeSpectrum.comap π.toRingHom '' W) := by
    apply cons.image_of_isClosedEmbedding embed
    rw [range_comap_of_surjective _ _ onto]
    exact PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg (IsNoetherian.noetherian _)
  have eq : affineConstructibleCoordinates π W =
      {x : Vec k n | parameterPoint (aeval x) ∈ PrimeSpectrum.comap π.toRingHom '' W} := by
    ext x
    constructor
    · rintro ⟨e, he, rfl⟩
      refine ⟨parameterPoint e, he, ?_⟩
      change parameterPoint (e.comp π) = _
      rw [comp_presentation]
    · rintro ⟨P, belongs, over⟩
      have ker : RingHom.ker π.toRingHom ≤ RingHom.ker (aeval (R := k) x).toRingHom := by
        intro g hg
        change g ∈ (parameterPoint (aeval x)).asIdeal
        rw [← over]
        change π g ∈ P.asIdeal
        exact (show π g = 0 from hg) ▸ P.asIdeal.zero_mem
      let e := π.liftOfSurjective onto (aeval x) ker
      have comp : e.comp π = aeval x := π.liftOfSurjective_comp onto (aeval x) ker
      have point : parameterPoint e = P := by
        apply embed.injective
        rw [over]
        change parameterPoint (e.comp π) = _
        rw [comp]
      refine ⟨e, show parameterPoint e ∈ W from point.symm ▸ belongs, funext fun i ↦ ?_⟩
      simp [affinePresentationCoordinates, e]
  exact eq ▸ affineSpace_spectral_complexity _ img

/-- Over an algebraically closed field, a finite-type constructible family has
a rational witness above each rational point of its spectral image. The image
condition retains every open test, including on positive-dimensional fibres. -/
theorem parameterPoint_mem_comap_image_iff [IsAlgClosed k] [Algebra.FiniteType k A]
    {B : Type} [CommRing B] [Algebra k B] (φ : B →ₐ[k] A)
    (W : Set (PrimeSpectrum A)) (cons : IsConstructible W) (b : B →ₐ[k] k) :
    parameterPoint b ∈ PrimeSpectrum.comap φ.toRingHom '' W ↔
      ∃ e : A →ₐ[k] k, parameterPoint e ∈ W ∧ e.comp φ = b := by
  classical
  constructor
  · rintro ⟨P, inW, over⟩
    obtain ⟨T, hT⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr cons
    rw [← hT] at inW
    obtain ⟨D, hD, basic⟩ : ∃ D ∈ T, P ∈ D.toSet := by
      simpa only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion, exists_prop] using inW
    simp only [PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus,
      Set.range_subset_iff, Set.singleton_subset_iff] at basic
    have jac : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
    obtain ⟨M, ⟨contains, maximal⟩, nonzero⟩ := Ideal.eq_jacobson_iff_notMem.mp
      (jac.out P.isPrime.isRadical) D.f basic.2
    let := Ideal.Quotient.field M
    let := finite_of_finite_type_of_isJacobsonRing k (A ⧸ M)
    let res := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ M))
      (IsAlgClosed.ringHom_bijective_of_isIntegral (algebraMap k (A ⧸ M)) (Algebra.isIntegral_def.mp inferInstance))
    let e := res.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k M)
    have kernel : (parameterPoint e).asIdeal = M := by
      ext a
      change res.symm (Ideal.Quotient.mk M a) = 0 ↔ a ∈ M
      rw [map_eq_zero_iff _ res.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨e, ?_, ?_⟩
    · rw [← hT]
      apply Set.mem_iUnion_of_mem D
      apply Set.mem_iUnion_of_mem hD
      simp only [PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus,
        Set.range_subset_iff, Set.singleton_subset_iff, kernel]
      exact ⟨fun i ↦ contains (basic.1 i), nonzero⟩
    · ext a
      let t := a - algebraMap k B (b a)
      have inP : φ t ∈ P.asIdeal := by
        change t ∈ (PrimeSpectrum.comap φ.toRingHom P).asIdeal
        rw [over]
        change b (a - algebraMap k B (b a)) = 0
        simp
      have annih : e (φ t) = 0 := (kernel.symm ▸ contains inP : φ t ∈ (parameterPoint e).asIdeal)
      simpa [t, sub_eq_zero] using annih
  · rintro ⟨e, he, rfl⟩
    exact ⟨parameterPoint e, he, rfl⟩

end DimensionGrowth
