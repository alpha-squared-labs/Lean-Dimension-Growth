/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilIsotropicComponent
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpacePolarTensor

/-! Evaluate a mixed cubic polar on two tangential vectors in the
actual quotient frame. Both the cross pairings and the remaining
regular block can thus be tested against the original weight budget. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] [CharZero k] {n m : ℕ}

/-- A third polar with two tangential arguments is exactly twice
the corresponding pencil pairing. The normal direction may have an
arbitrary tangential part. -/
theorem model_mixedPolar (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 2))
    (model : ∀ v, eval v F=quad (P.matrix (R v).2) (R v).1 +
      dot (fun i ↦ eval (R v).2 (P.b i)) (R v).1 + eval (R v).2 P.C)
    (z x y : Vec k n) (hx : (R x).2=0) (hy : (R y).2=0) :
    cubicMixedPolar F z x y=2*((R x).1 ⬝ᵥ (P.matrix (R z).2) *ᵥ (R y).1) := by
  let S := ((LinearMap.snd k (Vec k m) (Vec k 2)).comp R).ker
  let L := (LinearMap.fst k (Vec k m) (Vec k 2)).comp R
  let Q := P.matrix (R z).2
  have sym : Q.IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  let H := quadricHessian k n (polar F z)
  have spec := quadricHessian_spec (cubicPolar_homogeneous hom z)
  have diagonal (v) (hv : v∈S) : v ⬝ᵥ H *ᵥ v=2*((L.toMatrix' *ᵥ v) ⬝ᵥ Q *ᵥ (L.toMatrix' *ᵥ v)) := by
    rw [L.toMatrix'_mulVec]
    change quad H v=2*quad Q (R v).1
    rw [spec.2.2,P.model_tangentPolar hom R model hv z]
  rw [cubicMixedPolar_matrix]
  simpa only [L,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,LinearMap.fst_apply] using
    polarize_restricted_quadratic H spec.1 S L.toMatrix' Q sym 2 diagonal x hx y hy

/-- Each nonzero cross or residual coefficient on supported geometric
columns costs the sum of their assigned original weights. -/
theorem model_pairingWeight (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 2))
    (model : ∀ v, eval v F=quad (P.matrix (R v).2) (R v).1 +
      dot (fun i ↦ eval (R v).2 (P.b i)) (R v).1 + eval (R v).2 P.C)
    {w : Vec ℝ n} (weights : normalWeights F w) (z x y : Vec k n) (hx : (R x).2=0) (hy : (R y).2=0)
    {a b c : ℝ} (sz : supportedAtWeight w a z) (sx : supportedAtWeight w b x) (sy : supportedAtWeight w c y)
    (hit : (R x).1 ⬝ᵥ (P.matrix (R z).2) *ᵥ (R y).1≠0) : a+b+c≤1 := by
  apply cubicMixedPolar_weight weights sz sx sy
  rw [P.model_mixedPolar hom R model z x y hx hy]
  exact mul_ne_zero (by norm_num) hit

end DimensionGrowth.Pencil
