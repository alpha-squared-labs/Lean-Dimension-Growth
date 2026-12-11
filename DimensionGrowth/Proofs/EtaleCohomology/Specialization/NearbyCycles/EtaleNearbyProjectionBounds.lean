/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyProjection
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! Dimension bound for the affine projection in SGA 7 I, Exp. I, 4.2(ii).
Taking all primes in the generic fibre gives the bound for the whole affine
scheme, including when its coordinate algebra has zero divisors. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory DimensionGrowth.EtaleCompactSections
open scoped TensorProduct
open Algebra Cardinal
namespace DimensionGrowth.EtaleNearbyCycles

/-- Any integral quotient of a localization is algebraic over the
image of the original coordinate ring: denominators still act by units
after passage to the quotient. -/
private theorem quotient_algebraic_over_image {K A S D : Type} [Field K] [CommRing A] [CommRing S]
    [CommRing D] [IsDomain D] [Algebra K A] [Algebra K S] [Algebra K D] [Algebra A S]
    [IsScalarTower K A S] (M : Submonoid A) [IsLocalization M S]
    (q : S →ₐ[K] D) (surj : Function.Surjective q) :
    let g := q.comp (IsScalarTower.toAlgHom K A S)
    Algebra.IsAlgebraic g.range D := by
  let g := q.comp (IsScalarTower.toAlgHom K A S)
  constructor
  intro z
  obtain ⟨s,rfl⟩ := surj z
  obtain ⟨⟨a,m⟩,h⟩ := IsLocalization.surj M s
  let b := g.rangeRestrict m.val
  let c := g.rangeRestrict a
  have nz : b ≠ 0 := fun eq ↦ ((IsLocalization.map_units S m).map q.toMonoidHom).ne_zero (congrArg Subtype.val eq)
  refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C c,fun eq ↦ nz ?_,?_⟩
  · simpa [Polynomial.coeff_C_mul_X] using congrArg (fun p : Polynomial g.range ↦ p.coeff 1) eq
  · simp only [map_sub,map_mul,Polynomial.aeval_C,Polynomial.aeval_X,sub_eq_zero]
    change q (algebraMap A S m.val) * q s = q (algebraMap A S a)
    rw [mul_comm, ← map_mul, h]

private theorem projection_quotient_bound (K P A E S D : Type) [Field K] [CommRing P]
    [IsDomain P] [CommRing A] [Field E] [CommRing S] [CommRing D] [IsDomain D]
    [Algebra K A] [Algebra K P] [Algebra K E] [Algebra P E] [IsFractionRing P E]
    [IsScalarTower K P E] [Algebra K S] [Algebra K D] [Algebra A S] [IsScalarTower K A S]
    [Algebra E D] [IsScalarTower K E D] [Algebra.FiniteType K P]
    [Algebra.FiniteType K A] [Algebra.FiniteType E D]
    (M : Submonoid A) [IsLocalization M S] (q : S →ₐ[K] D) (surj : Function.Surjective q)
    (k d : ℕ) (dimP : (Algebra.trdeg K P).toNat = k)
    (bound : ringKrullDim A ≤ ((k+d:ℕ) : WithBot ℕ∞)) : ringKrullDim D ≤ d := by
  let g := q.comp (IsScalarTower.toAlgHom K A S)
  let C : Subalgebra K D := g.range
  have alg : Algebra.IsAlgebraic C D := quotient_algebraic_over_image M q surj
  have : Algebra.FiniteType K C := Algebra.FiniteType.of_surjective g.rangeRestrict g.rangeRestrict_surjective
  have eqc : Algebra.trdeg K C = Algebra.trdeg K D := by
    simpa only [trdeg_eq_zero (R:=C) (A:=D),add_zero] using trdeg_add_eq (A:=D) K C
  have : Algebra.IsAlgebraic P E := IsLocalization.isAlgebraic E (nonZeroDivisors P)
  have e : Algebra.trdeg K P = Algebra.trdeg K E := by
    simpa only [trdeg_eq_zero (R:=P) (A:=E),add_zero] using trdeg_add_eq (A:=E) K P
  have eq := trdeg_add_eq (A:=D) K E
  rw [← e,← eqc] at eq
  have nat := congrArg Cardinal.toNat eq
  rw [Cardinal.toNat_add trdeg_lt_aleph0_of_finiteType trdeg_lt_aleph0_of_finiteType] at nat
  rw [dimP] at nat
  have cb := (ringKrullDim_le_of_surjective g.rangeRestrict.toRingHom g.rangeRestrict_surjective).trans bound
  rw [finiteType_dimension_eq_trdeg (k:=K) (A:=C),← nat] at cb
  have small : (Algebra.trdeg E D).toNat ≤ d := by
    have eq' : k+(Algebra.trdeg E D).toNat ≤ k+d := by exact_mod_cast cb
    exact Nat.le_of_add_le_add_left eq'
  rw [finiteType_dimension_eq_trdeg (k:=E) (A:=D)]
  exact_mod_cast small

/-- A bound on the generic fibre after projecting to k coordinates,
for every finite-type affine algebra, including reducible and nonreduced
ones. Components that do not dominate parameter space contribute nothing. -/
theorem genericProjection_bound (K : Type) [Field K] (k d : ℕ)
    (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [Algebra (MvPolynomial (Fin k) K) A] [IsScalarTower K (MvPolynomial (Fin k) K) A]
    (bound : ringKrullDim A ≤ ((k+d:ℕ) : WithBot ℕ∞)) :
    let P := MvPolynomial (Fin k) K
    ringKrullDim ((FractionRing P) ⊗[P] A) ≤ d := by
  let P := MvPolynomial (Fin k) K
  let E := FractionRing P
  let S := E ⊗[P] A
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors P)
  let : Algebra A S := Algebra.TensorProduct.rightAlgebra
  have : Algebra.FiniteType P A := Algebra.FiniteType.of_restrictScalars_finiteType K P A
  have : IsScalarTower K A S := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply K P A, IsScalarTower.algebraMap_apply K P S,
      IsScalarTower.algebraMap_apply P A S]
  change Order.krullDim (PrimeSpectrum S) ≤ d
  rw [Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro p
  let D := S ⧸ p.asIdeal
  let q : S →ₐ[K] D := Ideal.Quotient.mkₐ K p.asIdeal
  have dim : (Order.coheight p : WithBot ℕ∞) = ringKrullDim D := by
    rw [Order.coheight_eq_krullDim_Ici,ringKrullDim_quotient]
    rfl
  rw [dim]
  exact projection_quotient_bound K P A E S D M q (Ideal.Quotient.mkₐ_surjective K p.asIdeal)
    k d (by simp [P,MvPolynomial.trdeg_of_isDomain]) bound

/-- The same bound holds on the geometric generic fibre and over every
intermediate algebraic extension of the parameter function field. -/
theorem geometricProjection_bound (K : Type) [Field K] (k d : ℕ)
    (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [Algebra (MvPolynomial (Fin k) K) A] [IsScalarTower K (MvPolynomial (Fin k) K) A]
    (bound : ringKrullDim A ≤ ((k+d:ℕ) : WithBot ℕ∞))
    (L : Type) [Field L] [Algebra (FractionRing (MvPolynomial (Fin k) K)) L]
    [Algebra.IsAlgebraic (FractionRing (MvPolynomial (Fin k) K)) L] :
    let P := MvPolynomial (Fin k) K
    let E := FractionRing P
    ringKrullDim ((E ⊗[P] A) ⊗[E] L) ≤ d := by
  let P := MvPolynomial (Fin k) K
  let E := FractionRing P
  let B := E ⊗[P] A
  have : Module.Free E B := Module.Free.of_divisionRing E B
  have : Module.Flat E B := Module.Flat.of_free
  have : FaithfulSMul B (B ⊗[E] L) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (Algebra.TensorProduct.includeLeft_injective (S:=E) (A:=B) (algebraMap E L).injective)
  have : Algebra.IsIntegral E L := Algebra.IsAlgebraic.isIntegral
  change ringKrullDim (B ⊗[E] L) ≤ d
  rw [dimension_eq_of_integral_extension (R:=B) (A:=B ⊗[E] L)]
  exact genericProjection_bound K k d A bound

end DimensionGrowth.EtaleNearbyCycles
