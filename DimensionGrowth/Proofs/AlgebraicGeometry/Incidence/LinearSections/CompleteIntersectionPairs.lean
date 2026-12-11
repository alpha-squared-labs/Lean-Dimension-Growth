/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.CompleteIntersectionUnmixed
public import DimensionGrowth.Proofs.Arithmetic.Divisibility.DivisibilityResultant
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.AdjoinRoot

/-! Membership in the ideal of a proper polynomial pair, including
at embedded and exceptional points. No geometric change of the marked
section is needed for this algebraic calculation. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

/-- A monic first equation gives a finite free algebra. The resultant
puts a nonzero scalar in the principal ideal of the second equation. -/
theorem monicPolynomialPair_detected {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R] (Q G : Polynomial R)
    (monic : Q.Monic) (coprime : IsRelPrime Q G) :
    detectedAtMinimalPrimes (Ideal.span {Q,G}) := by
  classical
  by_cases constant : Q.natDegree=0
  · have one : Q=1 := (Polynomial.eq_C_of_natDegree_eq_zero constant).trans (by
      rw [←constant,←Polynomial.leadingCoeff,monic.leadingCoeff,Polynomial.C_1])
    rw [one,Ideal.span_insert,Ideal.span_singleton_one,top_sup_eq]
    exact fun _ _ ↦ trivial
  let B := AdjoinRoot Q
  let mk := AdjoinRoot.mk Q
  let basis := AdjoinRoot.powerBasisAux' monic
  let _ : Module.Free R B := Module.Free.of_basis basis
  let _ : Module.Finite R B := Module.Finite.of_basis basis
  let d := Q.resultant G
  have nz : d ≠ 0 := resultant_ne_zero_of_relPrime monic.ne_zero coprime
  obtain ⟨a,b,_,_,res⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant Q G le_rfl le_rfl (Or.inl constant)
  have div : mk G ∣ algebraMap R B d := by
    refine ⟨mk b,?_⟩
    change mk (Polynomial.C d) = _
    rw [←res,map_add,map_mul,map_mul,show mk Q=0 from AdjoinRoot.mk_eq_zero.mpr dvd_rfl,zero_mul,zero_add]
  let I := Ideal.span {Q,G}
  have image : I.map mk = Ideal.span {mk G} := by
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,show mk Q=0 from AdjoinRoot.mk_eq_zero.mpr dvd_rfl,
      Ideal.span_insert,Ideal.span_singleton_zero,bot_sup_eq]
  have kernel : RingHom.ker mk ≤ I := fun f hf ↦
    I.mem_of_dvd (AdjoinRoot.mk_eq_zero.mp hf) (Ideal.subset_span (Set.mem_insert Q {G}))
  have onto : Function.Surjective mk := AdjoinRoot.mk_surjective
  have eq := (I.comap_map_of_surjective mk onto).trans (sup_eq_left.mpr kernel)
  rw [image] at eq
  change detectedAtMinimalPrimes I
  rw [←eq]
  exact (finiteFreePrincipal_detected (mk G) d nz div).comap mk onto

/-- Over any field, a relatively prime pair with nonzero first equation
has no embedded obstruction to testing membership at its minimal
primes. The normalization automorphism is used only inside this proof. -/
theorem polynomialPair_detectedAtMinimalPrimes {k : Type} [Field k] {n : ℕ}
    (Q G : Poly k (n+1)) (nz : Q ≠ 0) (coprime : IsRelPrime Q G) :
    detectedAtMinimalPrimes (Ideal.span {Q,G}) := by
  let e := (NoetherNormalization.varChange Q).trans (finSuccEquiv k n)
  let f := e Q
  let g := e G
  have unit : IsUnit f.leadingCoeff := NoetherNormalization.varChange_leadingCoeff_isUnit Q nz
  let q := unit.unit⁻¹ • f
  have monic : q.Monic := Polynomial.monic_of_isUnit_leadingCoeff_inv_smul unit
  have assoc : Associated q f := by
    dsimp only [q]
    rw [Units.smul_def,Polynomial.smul_eq_C_mul]
    exact associated_unit_mul_left _ _ (unit.unit⁻¹.isUnit.map Polynomial.C)
  have clean := monicPolynomialPair_detected q g monic
    (assoc.isRelPrime_iff_left.mpr (isRelPrime_equiv e.toRingEquiv coprime))
  let I := Ideal.span {Q,G}
  have same : Ideal.span {q,g}=I.map e.toRingHom := by
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,Ideal.span_insert,
      Ideal.span_insert,Ideal.span_singleton_eq_span_singleton.mpr assoc]
    rfl
  rw [same] at clean
  change detectedAtMinimalPrimes I
  exact (I.comap_map_of_bijective e.toRingHom e.bijective) ▸ clean.comap e.toRingHom e.surjective

end DimensionGrowth
