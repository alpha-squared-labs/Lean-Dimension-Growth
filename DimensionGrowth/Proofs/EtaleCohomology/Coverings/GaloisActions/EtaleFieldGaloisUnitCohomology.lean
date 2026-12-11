/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldGaloisCechVanishing
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldGaloisIntersectionCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisCechGroupComparison

/-! Ordinary group cohomology of finite Galois units supplies the actual higher
étale unit cohomology of geometric function fields. Only degrees three through
the target require group-cohomology input, because Hilbert 90 and Tsen handle
the first two degrees over all finite extensions. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EtaleField
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- For arbitrary fields and every positive degree, finite Galois group
cohomology vanishing through that degree implies small étale vanishing. -/
theorem etaleUnits_positive_of_finiteGalois (K : Type) [Field K] (n : ℕ)
    (van : ∀ (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E]
      (L : Type) [Field L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L]
      (q : ℕ), q ≤ n →
      IsZero (groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[E] L) Lˣ) (q+1))) :
    Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (.of K))) (n+1)) := by
  apply etaleUnits_positive_of_galoisCech K n
  intro E _ _ _ L _ _ _ _ q bound
  exact galoisUnitCech_exactAt_of_groupCohomology E L (q+1) (van E L q bound)

/-- For a finite extension of k(t) with k algebraically closed, start the finite
Galois group computations at degree three. The output is actual derived étale
cohomology on the full small site of the field. -/
theorem functionField_units_positive_of_finiteGalois (k K : Type) [Field k] [IsAlgClosed k] [Field K]
    [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K] (n : ℕ)
    (van : ∀ (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E]
      (L : Type) [Field L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L]
      (q : ℕ), 2 ≤ q → q ≤ n →
      IsZero (groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[E] L) Lˣ) (q+1))) :
    Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (.of K))) (n+1)) := by
  apply functionField_units_positive_of_galoisCech K k n
  intro E _ _ _ L _ _ _ _ q start bound
  exact galoisUnitCech_exactAt_of_groupCohomology E L (q+1) (van E L q start bound)

/-- The same finite group criterion applied directly to the function field of an
integral one-dimensional scheme locally of finite type over an algebraically closed field. -/
theorem geometricFunctionField_units_positive_of_finiteGalois {k : Type} [Field k] [IsAlgClosed k]
    {C : Scheme.{0}} [IsIntegral C] (p : C ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (dim : topologicalKrullDim C = 1) (n : ℕ)
    (van : ∀ (E : Type) [Field E] [Algebra C.functionField E] [FiniteDimensional C.functionField E]
      (L : Type) [Field L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L]
      (q : ℕ), 2 ≤ q → q ≤ n →
      IsZero (groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[E] L) Lˣ) (q+1))) :
    Subsingleton (Sheaf.H.{0} (etaleUnits (Spec C.functionField)) (n+1)) := by
  obtain ⟨φ,_,finite⟩ := geometricFunctionField_finite_parameter p dim
  let := φ.toAlgebra
  let : FiniteDimensional (RatFunc k) C.functionField := finite
  exact functionField_units_positive_of_finiteGalois k C.functionField n van

end DimensionGrowth.EtaleField
