/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeProductDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import TauCeti.RingTheory.MvPolynomial.Groebner.Map
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! Descent starting with a single geometric parameter component. Its
field of definition and the size of its Galois orbit need no bound. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- Galois-stability descends the ideal itself. Each polynomial of a
reduced monic Gröbner basis is fixed, since its leading monomial
determines it uniquely in the basis. -/
theorem galoisStableIdeal_descends (K E : Type) [Field K] [Field E] [Algebra K E] [IsGalois K E]
    {n : ℕ} (P : Ideal (Poly E n))
    (stable : ∀ σ : E ≃ₐ[K] E, P.map (MvPolynomial.map σ.toRingEquiv.toRingHom) = P) :
    (P.comap (MvPolynomial.map (algebraMap K E))).map (MvPolynomial.map (algebraMap K E)) = P := by
  classical
  let m := MonomialOrder.degLex (σ := Fin n)
  obtain ⟨G, reduced⟩ := m.exists_isReducedGroebnerBasis P
  let ι := algebraMap K E
  let φ := MvPolynomial.map (σ := Fin n) ι
  apply le_antisymm (Ideal.map_comap_le ..)
  calc
    P = Ideal.span G := reduced.isGroebnerBasis.ideal_eq_span
    _ ≤ (P.comap φ).map φ := Ideal.span_le.mpr (by
      intro g hg
      have fixed (σ : E ≃ₐ[K] E) : MvPolynomial.map σ.toRingEquiv.toRingHom g = g := by
        let ψ := σ.toRingEquiv.toRingHom
        have mapped := reduced.map (φ := ψ) σ.injective
        rw [stable σ] at mapped
        exact mapped.eq_of_degree_eq reduced (Set.mem_image_of_mem _ hg) hg
          (m.degree_map_of_injective σ.injective g)
      have defined : g ∈ Set.range φ := by
        apply mem_range_map_iff_coeffs_subset.mpr
        intro c hc
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
        apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
        intro σ
        change σ.toRingEquiv.toRingHom (g.coeff a) = g.coeff a
        simpa only [coeff_map] using congrArg (fun p : Poly E n ↦ p.coeff a) (fixed σ)
      obtain ⟨f, hf⟩ := defined
      rw [← hf]
      exact Ideal.mem_map_of_mem _ (show φ f ∈ P from hf ▸ reduced.isGroebnerBasis.subset hg))

/-- Coordinate extension of a prime or its conjugate preserves the
Hilbert dimension and degree; the rational vectors of a geometric
component also belong to each of its conjugates. -/
theorem conjugateComponent_geometry {K E : Type} [Field K] [Field E] [Algebra K E]
    {n d δ : ℕ} (P : Ideal (Poly E n)) (prime : IsProjectiveIdeal P) (degree : DimDegree P d δ)
    (σ : E ≃ₐ[K] E) :
    let Q := P.map (MvPolynomial.map σ.toRingEquiv.toRingHom)
    IsProjectiveIdeal Q ∧ DimDegree Q d δ ∧ ∀ x : Vec K n,
      extendVec (algebraMap K E) x ∈ zeroLocus E P → extendVec (algebraMap K E) x ∈ zeroLocus E Q := by
  let e := MvPolynomial.mapEquiv (Fin n) σ.toRingEquiv
  let Q := P.map e.toRingHom
  have mapped (g : Poly E n) : g ∈ Q ↔ e.symm g ∈ P := by
    rw [show Q = P.map e.toRingHom from rfl, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun ⟨f, hf, eq⟩ ↦ eq ▸ (e.symm_apply_apply f).symm ▸ hf,
      fun h ↦ ⟨e.symm g, h, e.apply_symm_apply g⟩⟩
  have pr : Q.IsPrime := by
    have eq : Q = P.comap e.symm.toRingHom := Ideal.ext mapped
    rw [eq]
    let : P.IsPrime := prime.2.1
    infer_instance
  obtain ⟨i, xi⟩ := prime.2.2
  have projective : IsProjectiveIdeal Q := by
    refine ⟨fun g hg t ↦ (mapped _).mpr ?_, pr, i, fun hi ↦ xi (by simpa [e] using (mapped _).mp hi)⟩
    change MvPolynomial.map σ.symm.toRingEquiv.toRingHom (homogeneousComponent t g) ∈ P
    rw [boundary_map_homogeneousComponent]
    exact prime.1 _ ((mapped _).mp hg) t
  refine ⟨projective, (dimDegree_map_coefficients _ P prime.1).mpr degree, ?_⟩
  intro x hx g hg
  obtain ⟨f, hf, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp (show g ∈ Q from hg)
  let y := extendVec (algebraMap K E) x
  have fixed : σ.toRingEquiv.toRingHom ∘ y = y := funext fun i ↦ σ.commutes (x i)
  change eval y (MvPolynomial.map σ.toRingEquiv.toRingHom f) = 0
  have eq := MvPolynomial.map_eval σ.toRingEquiv.toRingHom y f
  rw [fixed, show eval y f = 0 from hx _ hf, map_zero] at eq
  exact eq.symm

/-- Any geometric component either descends with its original embedded
degree, or its rational points lie in a proper intersection of two
components with that same degree. -/
theorem parameterComponent_descent (K : Type) [Field K] [CharZero K] {n d δ : ℕ}
    (P : Ideal (Poly (Alg K) n)) (prime : IsProjectiveIdeal P) (degree : DimDegree P d δ) :
    (∃ I : Ideal (Poly K n), IsProjectiveIdeal I ∧ DimDegree I d δ ∧
      I.map (MvPolynomial.map (algebraMap K (Alg K))) = P) ∨
    ∃ Q : Ideal (Poly (Alg K) n), IsProjectiveIdeal Q ∧ DimDegree Q d δ ∧ ¬ Q ≤ P ∧
      ∀ x : Vec K n, extendVec (algebraMap K (Alg K)) x ∈ zeroLocus (Alg K) P →
        extendVec (algebraMap K (Alg K)) x ∈ zeroLocus (Alg K) Q := by
  let E := Alg K
  let ι := algebraMap K E
  let φ := MvPolynomial.map (σ := Fin n) ι
  by_cases stable : ∀ σ : E ≃ₐ[K] E, P.map (MvPolynomial.map σ.toRingEquiv.toRingHom) = P
  · left
    let I := P.comap φ
    have eq := galoisStableIdeal_descends K E P stable
    obtain ⟨i, xi⟩ := prime.2.2
    let : P.IsPrime := prime.2.1
    have hI : IsProjectiveIdeal I := by
      refine ⟨fun f hf t ↦ ?_, inferInstanceAs (P.comap φ).IsPrime, i, fun mem ↦ xi (by
        simpa only [I, φ, Ideal.mem_comap, map_X] using mem)⟩
      change MvPolynomial.map ι (homogeneousComponent t f) ∈ P
      rw [boundary_map_homogeneousComponent]
      exact prime.1 _ hf t
    exact ⟨I, hI, (dimDegree_map_coefficients ι I hI.1).mp (eq ▸ degree), eq⟩
  · right
    push Not at stable
    obtain ⟨σ, ne⟩ := stable
    let Q := P.map (MvPolynomial.map σ.toRingEquiv.toRingHom)
    obtain ⟨primeQ, degreeQ, points⟩ := conjugateComponent_geometry P prime degree σ
    refine ⟨Q, primeQ, degreeQ, ?_, points⟩
    intro le
    obtain ⟨g, hg, ng⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne le ne)
    let : Q.IsPrime := primeQ.2.1
    have nz : Ideal.Quotient.mk Q g ≠ 0 := fun hz ↦ ng (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor le)
      (Ideal.Quotient.factor_surjective le) (mem_nonZeroDivisors_of_ne_zero nz)
      (show Ideal.Quotient.factor le (Ideal.Quotient.mk Q g) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hg)
    rw [coneDimension_of_dimDegree _ prime degree, coneDimension_of_dimDegree _ primeQ degreeQ] at drop
    have : d+1+1 ≤ d+1 := by exact_mod_cast drop
    omega

end DimensionGrowth
