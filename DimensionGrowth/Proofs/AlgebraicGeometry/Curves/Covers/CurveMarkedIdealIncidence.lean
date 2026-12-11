/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveMarkedIdealFamily
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.CurveConstructibleModuleZero
public import Mathlib.RingTheory.FiniteStability

/-! Constructibility of incidence with a moving effective divisor on
an affine curve. The product of the point ideals accounts for all
multiplicities when marked points coincide. -/

@[expose] public noncomputable section
open TensorProduct Topology
namespace DimensionGrowth.CurveMarkedIdeal

variable {k B R ι : Type} [Field k] [CommRing B] [Algebra k B] [IsNoetherianRing B]
  [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [Fintype ι]

/-- Point of the parameter spectrum associated to its scalar-valued evaluation. -/
def parameterPoint (b : B →ₐ[k] k) : PrimeSpectrum B := ⟨RingHom.ker b.toRingHom,RingHom.ker_isPrime b.toRingHom⟩

/-- A polynomial family of regular functions vanishes along the full moving
marked divisor on a constructible set in the parameter spectrum. -/
theorem sectionProduct_incidence_constructible (e : ι → R →ₐ[k] B) (z : B ⊗[k] R) :
    ∃ S : Set (PrimeSpectrum B), IsConstructible S ∧ ∀ b : B →ₐ[k] k,
      parameterPoint b ∈ S ↔ specialize b z ∈ sectionProduct (fun i ↦ b.comp (e i)) := by
  let T := B ⊗[k] R
  let J := sectionProduct (fun i ↦ AlgHom.liftEquiv k B R B (e i))
  let Q := T ⧸ J
  let q := Ideal.Quotient.mk J
  have : Module.Finite B Q := finite_sectionProduct _
  refine ⟨moduleZeroLocus B Q (q z),isConstructible_moduleZeroLocus B Q (q z),fun b ↦ ?_⟩
  let p := (parameterPoint b).asIdeal
  have onto : Function.Surjective b := fun a ↦ ⟨algebraMap k B a,b.commutes a⟩
  have : (parameterPoint b).asIdeal.IsMaximal := RingHom.ker_isMaximal_of_surjective b.toRingHom onto
  rw [mem_moduleZeroLocus_iff,Ideal.smul_top_eq_map,← map_sectionProduct]
  let s := (specialize (R := R) b).toRingHom
  change z ∈ Ideal.comap q (p.map (algebraMap B Q)) ↔ z ∈ Ideal.comap s (J.map s)
  have coeff : algebraMap B Q = q.comp (algebraMap B T) := rfl
  rw [coeff,← Ideal.map_map,Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective s (specialize_surjective b),← RingHom.ker_eq_comap_bot,
    ← RingHom.ker_eq_comap_bot,Ideal.mk_ker,ker_specialize,sup_comm]
  rfl

end DimensionGrowth.CurveMarkedIdeal
