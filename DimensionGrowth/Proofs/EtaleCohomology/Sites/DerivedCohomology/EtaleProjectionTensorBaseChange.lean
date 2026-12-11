/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.Algebra.Category.Ring.Basic

/-! Base change on a projected affine chart. The formulas on pure tensors
keep track both of the original chart and of the extended constant field. -/

@[expose] public noncomputable section
open scoped TensorProduct
namespace DimensionGrowth.EtaleNearbyCycles
variable {D P Ω S Ξ : Type} [CommRing D] [CommRing P] [CommRing Ω] [CommRing S] [CommRing Ξ]
  [Algebra D P] [Algebra D Ω] [Algebra P S] [Algebra D S] [IsScalarTower D P S]
  [Algebra P Ξ] [Algebra Ω Ξ]

section Chart

variable (R : Type) [CommRing R] [Algebra P R] [Algebra D R] [IsScalarTower D P R]
  (e : Ω ⊗[D] S ≃ₐ[Ω] Ξ)
  (coordinates : ∀ p : P, e (1 ⊗ₜ[D] algebraMap P S p) = algebraMap P Ξ p)

/-- Base change of the original chart over a strict parameter germ can be
computed over its geometric generic algebra, with the given parameters. -/
def projectionChartEquiv : Ω ⊗[D] (R ⊗[P] S) ≃+* Ξ ⊗[P] R := by
  let a : S ⊗[D] Ω ≃ₐ[P] Ξ := AlgEquiv.ofCommutes
    ((Algebra.TensorProduct.comm D S Ω).toRingEquiv.trans e.toRingEquiv) coordinates
  exact (Algebra.TensorProduct.comm D Ω (R ⊗[P] S)).toRingEquiv.trans
    ((Algebra.TensorProduct.assoc D P R R S Ω).toRingEquiv.trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) a).toRingEquiv.trans
        (Algebra.TensorProduct.comm P R Ξ).toRingEquiv))

theorem projectionChartEquiv_tmul (u : Ω) (r : R) (s : S) :
    projectionChartEquiv R e coordinates (u ⊗ₜ[D] (r ⊗ₜ[P] s)) = e (u ⊗ₜ[D] s) ⊗ₜ[P] r := rfl

end Chart

section Generic

variable (D K : Type) [CommRing D] [CommRing K] [Algebra D K] (k : ℕ)
local notation "P₀" => MvPolynomial (Fin k) D
local notation "Pη" => MvPolynomial (Fin k) K
local instance : Algebra (P₀) (Pη) := (MvPolynomial.map (algebraMap D K)).toAlgebra
variable (R : Type) [CommRing R] [Algebra (MvPolynomial (Fin k) D) R] [Algebra D R]
  [IsScalarTower D (MvPolynomial (Fin k) D) R]

/-- The coordinate algebra of the generic fibre computed from polynomial
parameters agrees with the base change over the trait itself. -/
def projectionGenericChartEquiv : K ⊗[D] R ≃+* (Pη) ⊗[P₀] R := by
  let e := MvPolynomial.algebraTensorAlgEquiv D K (σ := Fin k)
  let u := projectionChartEquiv (D := D) (P := (P₀)) (S := (P₀)) R e (fun p ↦ by
    change e (1 ⊗ₜ[D] p) = MvPolynomial.map (algebraMap D K) p
    simp [e])
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K)
    (((Algebra.TensorProduct.rid (P₀) (P₀) R).restrictScalars D).symm)).toRingEquiv.trans u

theorem projectionGenericChartEquiv_tmul (u : K) (r : R) :
    projectionGenericChartEquiv D K k R (u ⊗ₜ[D] r) = MvPolynomial.C u ⊗ₜ[P₀] r := by
  change MvPolynomial.algebraTensorAlgEquiv D K (u ⊗ₜ[D] (1 : P₀)) ⊗ₜ[P₀] r = _
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, map_one, Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]

/-- This comparison preserves the generic ground field. -/
def projectionGenericChartAlgEquiv : K ⊗[D] R ≃ₐ[K] (Pη) ⊗[P₀] R :=
  AlgEquiv.ofCommutes (projectionGenericChartEquiv D K k R) fun u ↦ projectionGenericChartEquiv_tmul D K k R u 1

end Generic

section FractionFields

variable (P Q L Z R : Type) [CommRing P] [CommRing Q] [CommRing L] [CommRing Z] [CommRing R]
  [Algebra P Q] [Algebra Q L] [Algebra L Z] [Algebra P R]
  [Algebra Q Z] [Algebra P Z] [IsScalarTower Q L Z] [IsScalarTower P Q Z]

/-- The two generic base changes and the original chart, with the
commutative-ring structure induced by their specified algebra maps. -/
abbrev projectedGenericModelRing := CommRingCat.of (Z ⊗[L] (L ⊗[Q] (Q ⊗[P] R)))

/-- Localization at the generic parameter and extension to its geometric
parameter field are the single base change from the original coordinates. -/
def projectedGenericModelEquiv :
    ↥(projectedGenericModelRing P Q L Z R) ≃ₐ[Z] Z ⊗[P] R :=
  (Algebra.TensorProduct.cancelBaseChange Q L Z Z (Q ⊗[P] R)).trans
    (Algebra.TensorProduct.cancelBaseChange P Q Z Z R)

theorem projectedGenericModelEquiv_symm_tmul (z : Z) (r : R) :
    (projectedGenericModelEquiv P Q L Z R).symm (z ⊗ₜ[P] r) = z ⊗ₜ[L] (1 ⊗ₜ[Q] (1 ⊗ₜ[P] r)) := by
  simp [projectedGenericModelEquiv]

end FractionFields
end DimensionGrowth.EtaleNearbyCycles
