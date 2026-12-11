/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleParameterPointComparison
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyProjection

/-! SGA 7 I, Exposé I, 4.2(ii). Choosing the affine projection at an actual
point of the special fibre, using the dimension of its reduced closure. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
namespace DimensionGrowth.EtaleNearbyCycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The reduced closure of a point in an affine chart computes its
topological dimension by the prime quotient of the coordinate ring. -/
theorem affinePoint_closureDimension {S : Type} [CommRing S] (y : Spec (.of S)) :
    topologicalKrullDim (closure ({y} : Set (Spec (.of S)))) = ringKrullDim (S ⧸ y.asIdeal) := by
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk y.asIdeal))
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have im : Set.range i = closure ({y} : Set (Spec (.of S))) := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk y.asIdeal)) = closure ({y} : Set (PrimeSpectrum S))
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, PrimeSpectrum.closure_singleton]
  rw [← im, ← i.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq]
  exact PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _

variable (D R : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
  [CommRing R] [Algebra D R] [Algebra.FiniteType D R] [Module.IsTorsionFree D R]
  (x : GeometricPoint (Spec (.of R)))
local notation "κ" => ResidueField D

/-- The dimension of the closure of the special point counts the independent
coordinates. The projection takes the actual geometric point to the special
generic prime in affine space over the trait. -/
theorem specialPoint_normalizedProjection
    (special : Ideal.comap (algebraMap D R) (x.hom default).asIdeal = maximalIdeal D) :
    ∃ (k : ℕ) (v : Fin k → R), ringKrullDim (R ⧸ (x.hom default).asIdeal) = k ∧
      ((x.map (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := D) v).toRingHom))).hom default).asIdeal =
        specialGenericPrime D k := by
  let ρ := (Spec.preimage x.hom).hom
  have kernel : (x.hom default).asIdeal = RingHom.ker ρ := by
    let z : Spec (.of x.residueField) := default
    change (x.hom z).asIdeal = _
    rw [← Spec.map_preimage x.hom]
    ext r
    change ρ r ∈ z.asIdeal ↔ ρ r = 0
    have : z.asIdeal.IsPrime := z.isPrime
    rw [z.asIdeal.eq_bot_of_prime, Ideal.mem_bot]
  rw [kernel] at special ⊢
  have : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
  let B := R ⧸ RingHom.ker ρ
  let π := Ideal.Quotient.mk (RingHom.ker ρ)
  let σ : κ →+* B := Ideal.Quotient.lift (maximalIdeal D) (π.comp (algebraMap D R)) (by
    intro t ht
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (show t ∈ Ideal.comap (algebraMap D R) (RingHom.ker ρ) from special.symm ▸ ht))
  let : Algebra (κ) B := σ.toAlgebra
  have over : π.comp (algebraMap D R) = σ.comp (residue D) := rfl
  have : IsScalarTower D (κ) B := IsScalarTower.of_algebraMap_eq' over
  have : Algebra.FiniteType (κ) B := Algebra.FiniteType.of_restrictScalars_finiteType D (κ) B
  obtain ⟨k, v, dim, _, ind, _⟩ := exists_special_projection D R B π Ideal.Quotient.mk_surjective over
  let : Algebra (κ) x.residueField := (ρ.kerLift.comp σ).toAlgebra
  let ι : B →ₐ[κ] x.residueField := { toRingHom := ρ.kerLift, commutes' := fun _ ↦ rfl }
  have transferred : AlgebraicIndependent (κ) (ι ∘ (π ∘ v)) :=
    (ι.algebraicIndependent_iff ρ.kerLift_injective).mpr ind
  exact ⟨k, v, dim, independentProjection_centre D k x v rfl transferred⟩

end DimensionGrowth.EtaleNearbyCycles
