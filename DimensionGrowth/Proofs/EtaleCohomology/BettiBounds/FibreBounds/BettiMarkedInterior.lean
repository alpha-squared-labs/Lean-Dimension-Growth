/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiBooleanClosure
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiPrescribedCut

/-! The marked open of a bounded affine support, in its actual
reduced closure and after restriction to any open chart. -/
public noncomputable section
open AlgebraicGeometry MvPolynomial Topology
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open CurveMarkedIdeal FourierConstructibleCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
local notation "P" => Poly k n

private theorem closedWitness {W : Set (PrimeSpectrum P)} (cons : IsConstructible W)
    (live : W.Nonempty) : ∃ x : Vec k n, parameterPoint (aeval x) ∈ W := by
  obtain ⟨p, hp⟩ := live
  let φ : k →ₐ[k] P := Algebra.ofId k P
  obtain ⟨a, ha, _⟩ := (parameterPoint_mem_comap_image_iff φ W cons (AlgHom.id k k)).mp
    ⟨p, hp, Subsingleton.elim _ _⟩
  let x : Vec k n := fun i ↦ a (X i)
  have eq : aeval x = a := by ext i; simp [x]
  exact ⟨x, eq.symm ▸ ha⟩

private theorem closure_of_coordinates (W : Set (PrimeSpectrum P)) (cons : IsConstructible W)
    (S : Set (Vec k n)) (points : ∀ x : Vec k n, parameterPoint (aeval x) ∈ W ↔ x ∈ S) :
    closure W = PrimeSpectrum.zeroLocus (vanishingIdeal k S : Set P) := by
  rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  suffices eq : PrimeSpectrum.vanishingIdeal W = vanishingIdeal k S by rw [eq]
  ext f
  rw [PrimeSpectrum.mem_vanishingIdeal, mem_vanishingIdeal_iff]
  constructor
  · intro h x hx
    exact h _ ((points x).mpr hx)
  · intro h p hp
    by_contra no
    obtain ⟨x, hx, nz⟩ := closedWitness (cons.inter (PrimeSpectrum.isConstructible_basicOpen (f := f)))
      ⟨p, hp, no⟩
    exact nz (h x ((points x).mp hx))

/-- A uniform finite list of polynomial tests decides membership in the
actual interior of the constructible support inside its reduced affine
closure. The same tests work on every open chart of that closure. -/
theorem uniformMarkedInterior (n b : ℕ) :
    ∃ c : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Set (Vec k n)) (cx : complexity S b),
      ∃ T : Finset (Poly k n), T.card ≤ c ∧ (∀ f ∈ T, f.totalDegree ≤ c) ∧
        ∀ (Y : Scheme.{0}) (π : Y ⟶ Spec (.of (fourierComponentRing S))) [IsOpenImmersion π] (p q : Y),
          (∀ f ∈ T, Ideal.Quotient.mk (vanishingIdeal k S) f ∈ (π p).asIdeal ↔
            Ideal.Quotient.mk (vanishingIdeal k S) f ∈ (π q).asIdeal) →
          (p ∈ interior (π ⁻¹' fourierSchemeDomain S cx) ↔ q ∈ interior (π ⁻¹' fourierSchemeDomain S cx)) := by
  obtain ⟨c, bound⟩ := polynomialTests_markedOpen_uniform n (b*b+b)
  refine ⟨c, fun k _ _ S cx ↦ ?_⟩
  obtain ⟨t, zs, count, degree, sub, _, rule⟩ := boundedZeroPatterns cx
  let W := polynomialPatternLocus t zs
  let I := vanishingIdeal k S
  let j := PrimeSpectrum.comap (Ideal.Quotient.mk I)
  have points (x : Vec k n) : parameterPoint (aeval x) ∈ W ↔ x ∈ S := by
    rw [rule x]
    change t.filter (fun f ↦ aeval x f = 0) ∈ zs ↔ zeroPattern t x ∈ zs
    rfl
  have cl := closure_of_coordinates W (polynomialPatternLocus_constructible t zs sub) S points
  have ran : Set.range j = closure W := by
    rw [cl]
    simpa only [Ideal.mk_ker] using range_comap_of_surjective _ (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have mask : fourierSchemeDomain S cx = j ⁻¹' W := primePattern_domain S t cx zs sub rule
  let O := (closure (closure W ∩ Wᶜ))ᶜ
  have interior_eq : interior (fourierSchemeDomain S cx) = j ⁻¹' O := by
    rw [mask, interior_eq_compl_closure_compl]
    change (closure (j ⁻¹' Wᶜ))ᶜ = _
    rw [(PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective).isEmbedding.closure_eq_preimage_closure_image,
      Set.image_preimage_eq_range_inter, ran]
    rfl
  obtain ⟨T, size, deg, same⟩ := bound k W (polynomialPatternLocus_tests t zs (count.trans (Nat.le_add_right ..))
    (fun f hf ↦ (degree f hf).trans (Nat.le_add_left ..)))
  refine ⟨T, size, deg, fun Y π _ p q eq ↦ ?_⟩
  rw [← π.isOpenEmbedding.isOpenMap.preimage_interior_eq_interior_preimage π.continuous, interior_eq]
  exact same (j (π p)) (j (π q)) eq

end DimensionGrowth.BettiPhaseGraph
