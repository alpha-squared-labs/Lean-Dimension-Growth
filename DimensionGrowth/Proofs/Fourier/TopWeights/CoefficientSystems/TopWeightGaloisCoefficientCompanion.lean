/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyCurvePropagation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RestrictScalarsCharpoly
import all DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightIrreducibleCurvePurity

/-! A single real companion of the restriction of scalars gives companions
at all embeddings of a finite Galois coefficient field. The other conjugates
of the original representation account for the whole residual factor. -/
public noncomputable section
open AlgebraicGeometry Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

/-- The polynomial of a restriction of scalars over a finite Galois extension
is the product of all conjugate characteristic polynomials, with multiplicity. -/
theorem restrictScalarsMatrix_charpoly_conjugates {F E : Type} [Field F] [Field E]
    [Algebra F E] [Infinite F] [IsGalois F E] {l r : ℕ}
    (b : Module.Basis (Fin l) F E) (M : Matrix (Fin r) (Fin r) E) :
    letI := Module.Finite.of_basis b
    (restrictScalarsMatrix b M).charpoly.map (algebraMap F E) =
      ∏ h : Gal(E/F), M.charpoly.map h.toRingHom := by
  classical
  have : FiniteDimensional F E := Module.Finite.of_basis b
  rw [restrictScalarsMatrix_eq_toMatrix,LinearMap.charpoly_toMatrix]
  apply Polynomial.eq_of_infinite_eval_eq _ _
  apply Set.Infinite.mono (s := Set.range (algebraMap F E)) _ (Set.infinite_range_of_injective (algebraMap F E).injective)
  rintro _ ⟨x,rfl⟩
  simp only [Set.mem_ofPred_eq,Polynomial.eval_map_apply,Polynomial.eval_prod,eval_charpoly_restrictScalars,
    Algebra.norm_eq_prod_automorphisms, Matrix.charpoly_mulVecLin]
  apply Finset.prod_congr rfl
  intro h _
  conv_rhs => rw [←h.commutes x]
  exact (Polynomial.eval_map_apply (p:=M.charpoly) (f:=h.toRingHom) (algebraMap F E x)).symm

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [Field E] [Algebra ℚ_[ℓ] E] [IsGalois ℚ_[ℓ] E]
    {l r : ℕ} (b : Module.Basis (Fin l) ℚ_[ℓ] E)
    {K : Type} [Field K] [Fintype K] {X : Scheme.{0}} [ConnectedSpace X]
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] (x : GeometricPoint X)
    (ρ : EtaleFundamentalGroup X x →* GL (Fin r) E) (ct : Continuous (restrictScalarsRep b ρ))
local notation "Fr" y:arg => geometricFrobeniusFamily f x (y)

include ct in
/-- When the rational restriction of scalars is realizable, one companion
over the coefficient field works simultaneously at every complex embedding
extending the given rational embedding. -/
theorem coefficientCompanion_of_realizableRestriction (ι : ℚ_[ℓ] →+* ℂ)
    (real : IsIotaRealizable f x ι (restrictScalarsRep b ρ)) :
    ∃ (s : ℕ) (τ : EtaleFundamentalGroup X x →* GL (Fin s) E),
      Continuous (restrictScalarsRep b τ) ∧ ∀ (h : E →+* ℂ),
        (∀ a, h (algebraMap ℚ_[ℓ] E a) = ι a) → ∀ (y : closedPoints X) (j : ℕ),
        h (((ρ (Fr y)).val.charpoly * (τ (Fr y)).val.charpoly).coeff j) ∈ Set.range ((↑) : ℝ → ℂ) := by
  classical
  have : FiniteDimensional ℚ_[ℓ] E := Module.Finite.of_basis b
  let B := BigEtaleSite.containing X
  let U := B.obj X (BigEtaleSite.contains_containing _)
  let τ (a : Gal(E/ℚ_[ℓ])) := (GeneralLinearGroup.map a.toRingHom).comp ρ
  have cτ (a : Gal(E/ℚ_[ℓ])) : Continuous (restrictScalarsRep b (τ a)) := by
    let twist : Algebra E E := a.toRingHom.toAlgebra
    have : @IsScalarTower ℚ_[ℓ] E E _ twist.toSMul _ := IsScalarTower.of_algebraMap_eq (fun z ↦ (a.commutes z).symm)
    exact continuous_restrictScalarsRep_map B U x b b ct
  obtain ⟨m,ψ,cψ,real⟩ := real
  let ψ' := (GeneralLinearGroup.map (algebraMap ℚ_[ℓ] E)).comp ψ
  have cψ' : Continuous (restrictScalarsRep b ψ') := continuous_restrictScalarsRep b _
    (continuous_restrictScalarsMatrix_map b (Units.continuous_val.comp cψ))
  obtain ⟨n,ξ,cξ,pol⟩ := remainingBlockRepresentation b (fun _ : Gal(E/ℚ_[ℓ]) ↦ r) τ cτ ψ' cψ' (Finset.univ.erase 1)
  refine ⟨n,ξ,cξ,fun h hh y j ↦ ?_⟩
  let g := Fr y
  have id (g : EtaleFundamentalGroup X x) : (τ 1 g).val = (ρ g).val := by
    ext i j
    rfl
  have χ (g : EtaleFundamentalGroup X x) : (restrictScalarsRep b ρ g).val.charpoly.map (algebraMap ℚ_[ℓ] E) =
      ∏ a, (τ a g).val.charpoly := by
    rw [restrictScalarsRep_val,restrictScalarsMatrix_charpoly_conjugates]
    exact Finset.prod_congr rfl (fun a _ ↦ (Matrix.charpoly_map _ _).symm)
  have eq : (ρ g).val.charpoly * (ξ g).val.charpoly =
      ((restrictScalarsRep b ρ g).val.charpoly * (ψ g).val.charpoly).map (algebraMap ℚ_[ℓ] E) := by
    rw [Polynomial.map_mul,χ,pol,←mul_assoc,←id,Finset.mul_prod_erase _ (fun t : Gal(E/ℚ_[ℓ]) ↦ (τ t g).val.charpoly) (Finset.mem_univ 1)]
    exact congrArg (_ * ·) (Matrix.charpoly_map _ _)
  change h (((ρ g).val.charpoly * (ξ g).val.charpoly).coeff j) ∈ _
  rw [eq,Polynomial.coeff_map,hh]
  exact real y j

end DimensionGrowth
