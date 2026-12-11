/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityChart
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! The finite map in Katz–Laumon, Lemma 2.4.2, on the chart where
the frequency y is invertible. Its fibre at ξ = 0 has length q and a
single geometric point. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
variable {A : Type} [CommRing A] (q : ℕ) (ξ : A) (y : Aˣ)

/-- Monic reciprocal equation after dividing by the nonzero frequency. -/
abbrev infinityFinitePolynomial : Polynomial A :=
  X^q - C (ξ * ↑(y⁻¹)) * (1-X^(q-1))

private theorem lowerDegree (hq : 0 < q) :
    (C (ξ * ↑(y⁻¹)) * (1-(X : Polynomial A)^(q-1))).natDegree < q := by
  refine (natDegree_C_mul_le ..).trans_lt ((natDegree_sub_le _ _).trans_lt ?_)
  exact max_lt (by simpa using hq) ((natDegree_X_pow_le _).trans_lt (by omega))

/-- The cover is finite free of degree q over the full nonzero-frequency
reciprocal chart, including infinity. -/
def infinityFiniteBasis [Nontrivial A] (hq : 0 < q) :
    Module.Basis (Fin q) A (AdjoinRoot (infinityFinitePolynomial q ξ y)) := by
  have lower := lowerDegree q ξ y hq
  have mon : (infinityFinitePolynomial q ξ y).Monic :=
    monic_X_pow_sub (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 lower))
  have deg : (infinityFinitePolynomial q ξ y).natDegree = q := by
    rw [infinityFinitePolynomial,natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
    simpa using lower
  exact (AdjoinRoot.powerBasisAux' mon).reindex (finCongr deg)

variable {B : Type} [CommRing B] [Algebra A B]
local notation "ξB" => algebraMap A B ξ
local notation "yB" => Units.map (algebraMap A B : A →* B) y
local notation "P" => infinityFinitePolynomial q ξ y

private theorem finiteRoot_iff (t : B) :
    (P).eval₂ (algebraMap A B) t = 0 ↔ (ξB) * (1-t^(q-1)) = t^q * yB := by
  simp only [infinityFinitePolynomial,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,eval₂_one,map_mul,
    sub_eq_zero]
  constructor
  · intro h
    calc
      _ = ((ξB) * (algebraMap A B) ↑(y⁻¹) * (1-t^(q-1))) * (yB : B) := by
        change _ = _ * (algebraMap A B) (y : A)
        rw [mul_right_comm _ (1-t^(q-1)), mul_assoc (ξB), ← map_mul, Units.inv_mul, map_one, mul_one]
      _ = _ := congrArg (· * _) h.symm
  · intro h
    calc
      _ = (t^q * (yB : B)) * ↑((yB)⁻¹) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [← h]; change _ * (algebraMap A B) ↑(y⁻¹) = _; ring

/-- With ξ and y prescribed, the finite algebra represents precisely the
points on the compactified cover with that frequency. -/
def infinityFinitePoints :
    (AdjoinRoot (P) →ₐ[A] B) ≃ {v : InfinityCoverPoint B q (ξB) // v.y = yB} where
  toFun f := ⟨⟨f (AdjoinRoot.root (P)), yB, (finiteRoot_iff q ξ y _).1 (AdjoinRoot.aeval_algHom_eq_zero (P) f)⟩, rfl⟩
  invFun v := AdjoinRoot.liftAlgHom (P) (Algebra.ofId A B) v.val.t
    ((finiteRoot_iff q ξ y _).2 (v.val.equation.trans (congrArg (fun u : Bˣ => v.val.t^q * (u : B)) v.property)))
  left_inv f := by ext; simp
  right_inv v := by
    apply Subtype.ext
    apply InfinityCoverPoint.ext
    · exact AdjoinRoot.liftAlgHom_root ..
    · exact v.property.symm

@[simp] theorem infinityFinitePoints_t (f : AdjoinRoot (P) →ₐ[A] B) :
    ((infinityFinitePoints q ξ y f).val).t = f (AdjoinRoot.root (P)) := by rfl

@[simp] theorem infinityFinitePoints_symm_root (v : {v : InfinityCoverPoint B q (ξB) // v.y = yB}) :
    (infinityFinitePoints q ξ y).symm v (AdjoinRoot.root (P)) = v.val.t :=
  AdjoinRoot.liftAlgHom_root ..

/-- The scheme fibre at infinity is defined by t^q, including its nilpotents. -/
theorem infinityFinitePolynomial_zero : infinityFinitePolynomial q (0:A) y = X^q := by
  simp [infinityFinitePolynomial]

/-- On a reduced test algebra, infinity has exactly one point above each
nonzero frequency. -/
def infinityReducedFibre [IsReduced A] (hq : 0 < q) : InfinityCoverPoint A q 0 ≃ Aˣ where
  toFun v := v.y
  invFun y := ⟨0,y, by simp [zero_pow hq.ne']⟩
  right_inv _ := rfl
  left_inv v := by
    apply InfinityCoverPoint.ext
    · have h := v.equation
      have nil : IsNilpotent v.t := ⟨q, by
        apply (v.y.isUnit.mul_left_inj).mp
        simpa using h.symm⟩
      exact (isNilpotent_iff_eq_zero.mp nil).symm
    · rfl

end DimensionGrowth.Fourier
