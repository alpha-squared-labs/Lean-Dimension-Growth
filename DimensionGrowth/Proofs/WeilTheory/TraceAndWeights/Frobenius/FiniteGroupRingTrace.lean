/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.FiniteProjectiveTrace
public import TauCeti.Algebra.MonoidAlgebra.Basis

/-! Extracting a coefficient of the projective trace by translation.
See the Stacks Project, §64.15, and TauCeti's regular group-ring trace. -/
@[expose] public noncomputable section
namespace DimensionGrowth.FiniteProjectiveTrace

variable {R G : Type*} [CommRing R] [CommGroup G] [Fintype G]
local notation "A" => MonoidAlgebra R G

private theorem trace_restrict_pi {n : ℕ} (v : Module.End A (Fin n → A)) :
    LinearMap.trace R _ (v.restrictScalars R) =
      (Fintype.card G : R) * (LinearMap.trace A _ v).coeff 1 := by
  classical
  let b := MonoidAlgebra.basis G R
  let c := Pi.basisFun A (Fin n)
  have diag (z : A) (g : G) : Algebra.leftMulMatrix b z g g = z.coeff 1 := by
    simp [Algebra.leftMulMatrix_eq_repr_mul, b]
  rw [LinearMap.trace_eq_matrix_trace R (b.smulTower' c), LinearMap.restrictScalars_toMatrix,
    LinearMap.trace_eq_matrix_trace A c, Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
  simp [Matrix.diag, Matrix.comp_apply, diag, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.mul_sum, nsmul_eq_mul]

/-- The scalar trace of the endomorphism translated by the inverse of `g`
is the group order times the `g`-coefficient of the original projective trace. -/
theorem translated_restrictScalars {P : Type*} [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P] [Module R P] [IsScalarTower R A P]
    [Module.Finite R P] [Module.Projective R P] (u : Module.End A P) (g : G) :
    value ((MonoidAlgebra.single g⁻¹ (1 : R) • u).restrictScalars R) =
      (Fintype.card G : R) * (value u).coeff g := by
  obtain ⟨n,p,i,h⟩ := exists_retract (R := A) (M := P)
  have split : p.restrictScalars R ∘ₗ i.restrictScalars R = LinearMap.id :=
    LinearMap.ext fun x ↦ DFunLike.congr_fun h x
  let s : A := MonoidAlgebra.single g⁻¹ 1
  have factor : i.restrictScalars R ∘ₗ (s • u).restrictScalars R ∘ₗ p.restrictScalars R =
      (s • (i ∘ₗ u ∘ₗ p)).restrictScalars R := LinearMap.ext fun x ↦ map_smul i s (u (p x))
  rw [value_eq _ _ split, value_eq i p h, onRetract, onRetract, factor, trace_restrict_pi,
    map_smul, smul_eq_mul]
  simp [s]

end DimensionGrowth.FiniteProjectiveTrace
