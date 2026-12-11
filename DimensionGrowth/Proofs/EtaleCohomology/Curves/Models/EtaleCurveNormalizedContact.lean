/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Divisors.CurveCompleteFibreContact
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveContactPolePlaces
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveSeparatingParameter

/-! A separating parameter on the actual function field supplies the
complete bounded-contact open on the normalization. The valuations used
to bound the moving numerator at infinity are precisely those of the
ordinary closed stalks of the proper curve. -/

@[expose] public noncomputable section
open Polynomial AlgebraicGeometry DimensionGrowth.CurveInterpolation
namespace DimensionGrowth.EtaleCompactSections

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2 : k)]
  {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]

/-- The complete-fibre contact assertion on the normalization of the line
in the given function field. Every valuation bound at infinity agrees
with the ordinary integer order at the corresponding pole. -/
def HasNormalizedCompleteContact [Algebra k C.functionField] (g : RatFunc k →ₐ[k] C.functionField) : Prop :=
  letI := g.toRingHom.toAlgebra
  let φ := g.toRingHom.comp (algebraMap k[X] (RatFunc k))
  letI := φ.toAlgebra
  letI : IsScalarTower k k[X] C.functionField := .of_algebraMap_eq fun a ↦ by
    change algebraMap k C.functionField a = g (algebraMap k[X] (RatFunc k) (Polynomial.C a))
    rw [RatFunc.algebraMap_C]
    exact (g.commutes a).symm
  let R := integralClosure k[X] C.functionField
  let e := (integralClosure k[X] C.functionField).val.restrictScalars k
  let t := g RatFunc.X
  ∃ (_ : Module.Finite k[X] R) (v : contactPolePlaces C t → Valuation C.functionField (WithZero (Multiplicative ℤ))),
    (∀ x a, a ≠ 0 → (v x a ≤ 1 ↔ 0 ≤ C.ord a x.val.val)) ∧
    ∀ n : ℕ, ∃ f : k[X], f ≠ 0 ∧ Algebra.Etale k[X] (localizedParameterChart R f) ∧
      ∃ (s : Finset k) (c : k), c ∉ s ∧ n ≤ s.card ∧
        (∀ u, u = c ∨ u ∈ s → ∀ q : (rationalParameterIdeal u).primesOver R,
          (Ring.ord (Localization.AtPrime q.val) (algebraMap k[X] _ (X - Polynomial.C u))).toNat = 1) ∧
        ∃ o : (rationalParameterIdeal c).primesOver R, CompleteFibreContact f s o e v

/-- Every proper integral geometric curve with DVRs at its closed points
has a separating parameter for which the complete normalized contact
family and all the ordinary pole bounds are realized. -/
theorem geometricCurve_normalizedCompleteContact_finite (f : C ⟶ Spec (.of k)) [IsProper f]
    (dim : topologicalKrullDim C = 1)
    (regular : ∀ x : closedPoints C, IsDiscreteValuationRing (C.presheaf.stalk x.val)) :
    letI := (EtaleField.functionFieldConstants f).toAlgebra
    ∃ g : RatFunc k →ₐ[k] C.functionField, Transcendental k (g RatFunc.X) ∧
      (letI := g.toRingHom.toAlgebra; FiniteDimensional (RatFunc k) C.functionField) ∧ HasNormalizedCompleteContact g := by
  let := (EtaleField.functionFieldConstants f).toAlgebra
  obtain ⟨g,tr,finite,sep⟩ := geometricCurve_separatingRationalMap f dim
  refine ⟨g,tr,finite,?_⟩
  let := g.toRingHom.toAlgebra
  let φ := g.toRingHom.comp (algebraMap k[X] (RatFunc k))
  let := φ.toAlgebra
  have : IsScalarTower k[X] (RatFunc k) C.functionField := .of_algebraMap_eq' rfl
  have : IsScalarTower k k[X] C.functionField := .of_algebraMap_eq fun a ↦ by
    change algebraMap k C.functionField a = g (algebraMap k[X] (RatFunc k) (Polynomial.C a))
    rw [RatFunc.algebraMap_C]
    exact (g.commutes a).symm
  let R := integralClosure k[X] C.functionField
  let e := (integralClosure k[X] C.functionField).val.restrictScalars k
  let t := g RatFunc.X
  have finiteNorm : Module.Finite k[X] R := finite_polynomial_normalization_of_perfect k C.functionField
  have : IsDedekindDomain R := polynomialNormalization_dedekind k C.functionField
  have : Module.Flat k[X] R := polynomialNormalization_flat k C.functionField
  have : IsFractionRing R C.functionField :=
    IsIntegralClosure.isFractionRing_of_finite_extension k[X] (RatFunc k) C.functionField R
  let v (x : contactPolePlaces C t) := contactClosedValuation x.val
  have : ∀ x, (v x).IsTrivialOn k := fun x ↦ contactClosedValuation_trivial f rfl x.val
  have nz : t ≠ 0 := tr.ne_zero
  have : Finite (contactPolePlaces C t) := finite_contactPolePlaces dim t nz
  refine ⟨finiteNorm,v,fun x a h ↦ contactClosedValuation_le_one dim x.val a h,fun n ↦ ?_⟩
  have : Algebra.IsSeparable (FractionRing k[X]) (FractionRing R) :=
    separable_fractionRing_of_models (P := k[X]) (R := R) (K := RatFunc k) (F := C.functionField)
  have param (p : k[X]) : e (algebraMap k[X] R p) = p.aeval t := by
    change φ p = p.aeval t
    have eq : φ = (aeval (R := k) t).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro a
        change g (algebraMap k[X] (RatFunc k) (Polynomial.C a)) = _
        rw [RatFunc.algebraMap_C]
        exact (g.commutes a).trans (Polynomial.aeval_C t a).symm
      · change g (algebraMap k[X] (RatFunc k) Polynomial.X) = _
        rw [RatFunc.algebraMap_X]; simp [t]
    exact RingHom.congr_fun eq p
  exact exists_completeFibre_contact_of_separable e t param v (fun x ↦ contactPolePlace_one_lt dim t nz x) n

/-- The bounded contact family uses the actual closed valuations of the curve. -/
theorem geometricCurve_normalizedCompleteContact (f : C ⟶ Spec (.of k)) [IsProper f]
    (dim : topologicalKrullDim C = 1)
    (regular : ∀ x : closedPoints C, IsDiscreteValuationRing (C.presheaf.stalk x.val)) :
    letI := (EtaleField.functionFieldConstants f).toAlgebra
    ∃ g : RatFunc k →ₐ[k] C.functionField, Transcendental k (g RatFunc.X) ∧ HasNormalizedCompleteContact g := by
  obtain ⟨g,tr,_,contact⟩ := geometricCurve_normalizedCompleteContact_finite f dim regular
  exact ⟨g,tr,contact⟩

end DimensionGrowth.EtaleCompactSections
