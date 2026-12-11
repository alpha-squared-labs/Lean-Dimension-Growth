/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing.Basis
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic

/-! The degree of the norm over `k[x]` is the pole order on a Weierstrass
coordinate ring. These elementary filtration calculations apply in every
characteristic and include singular Weierstrass models. -/

@[expose] public noncomputable section
open Polynomial WeierstrassCurve
open scoped Polynomial.Bivariate Classical
namespace DimensionGrowth.WeierstrassPole

variable {k : Type*} [Field k] (W : WeierstrassCurve.Affine k)

private theorem norm_zero : Algebra.norm k[X] (0 : W.CoordinateRing) = 0 :=
  (Algebra.norm_eq_zero_iff_of_basis (Affine.CoordinateRing.basis W)).2 rfl

/-- Degree of the norm, including the value minus infinity at zero. -/
def weight (f : W.CoordinateRing) : WithBot ℕ :=
  (Algebra.norm k[X] f).degree

/-- Natural-valued pole order, with value zero at the zero function. -/
def order (f : W.CoordinateRing) : ℕ := (Algebra.norm k[X] f).natDegree

theorem weight_zero : weight W 0 = ⊥ := by simp [weight, norm_zero]

theorem weight_of_ne {f : W.CoordinateRing} (hf : f ≠ 0) : weight W f = ↑(order W f) :=
  degree_eq_natDegree (Algebra.norm_ne_zero_iff_of_basis (Affine.CoordinateRing.basis W) |>.2 hf)

theorem weight_add_le (f g : W.CoordinateRing) :
    weight W (f+g) ≤ max (weight W f) (weight W g) := by
  obtain ⟨p,q,rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq f
  obtain ⟨u,v,rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq g
  rw [add_add_add_comm,←add_smul,←add_smul]
  simp only [weight,Affine.CoordinateRing.degree_norm_smul_basis]
  rw [max_max_max_comm,max_add_add_right,←smul_max_of_nonneg (Nat.zero_le 2),
    ←smul_max_of_nonneg (Nat.zero_le 2)]
  gcongr <;> exact degree_add_le _ _

theorem order_add_le (f g : W.CoordinateRing) :
    order W (f+g) ≤ max (order W f) (order W g) :=
  le_max_iff.2 <| (le_max_iff.1 (weight_add_le W f g)).imp natDegree_le_natDegree
    natDegree_le_natDegree

theorem weight_neg (f : W.CoordinateRing) : weight W (-f) = weight W f := by
  obtain ⟨p,q,rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq f
  rw [neg_add,←neg_smul,←neg_smul]
  simp only [weight,Affine.CoordinateRing.degree_norm_smul_basis,degree_neg]

theorem order_sum_le {ι : Type*} (S : Finset ι) (u : ι → W.CoordinateRing) (D : ℕ)
    (hu : ∀ i ∈ S, order W (u i) ≤ D) : order W (∑ i ∈ S, u i) ≤ D := by
  induction S using Finset.induction_on with
  | empty => simp [order, norm_zero]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (order_add_le ..).trans (max_le (hu i (Finset.mem_insert_self ..))
      (ih (fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))))

theorem order_mul {f g : W.CoordinateRing} (hf : f ≠ 0) (hg : g ≠ 0) :
    order W (f*g) = order W f + order W g := by
  rw [order,map_mul,natDegree_mul
    ((Algebra.norm_ne_zero_iff_of_basis (Affine.CoordinateRing.basis W)).2 hf)
    ((Algebra.norm_ne_zero_iff_of_basis (Affine.CoordinateRing.basis W)).2 hg)]
  rfl

theorem order_mul_le (f g : W.CoordinateRing) :
    order W (f*g) ≤ order W f + order W g := by
  simpa only [order,map_mul] using (natDegree_mul_le (p:=Algebra.norm k[X] f) (q:=Algebra.norm k[X] g))

theorem order_pow (f : W.CoordinateRing) (m : ℕ) : order W (f^m) = m * order W f := by
  simp [order,natDegree_pow]

theorem order_smul_le (c : k) (f : W.CoordinateRing) : order W (c • f) ≤ order W f := by
  rw [Algebra.smul_def]
  refine (order_mul_le ..).trans ?_
  suffices h : order W (algebraMap k W.CoordinateRing c) = 0 by simp [h]
  rw [IsScalarTower.algebraMap_apply k k[X] W.CoordinateRing,order,Algebra.norm_algebraMap]
  simp [Polynomial.algebraMap_eq]

/-- The first `m` powers of `x` and their products with `y`. -/
def monomial (m : ℕ) (i : Fin m × Fin 2) : W.CoordinateRing :=
  Affine.CoordinateRing.basisMonomials W (i.1.val,i.2)

def monomialOrder {m : ℕ} (i : Fin m × Fin 2) : ℕ := 2*i.1.val + 3*i.2.val

theorem monomial_independent (m : ℕ) : LinearIndependent k (monomial W m) :=
  (Affine.CoordinateRing.basisMonomials W).linearIndependent.comp
    (fun i : Fin m × Fin 2 ↦ (i.1.val,i.2)) (fun _i _j h ↦ Prod.ext
      (Fin.ext (congrArg Prod.fst h)) (congrArg (Prod.snd (α:=ℕ)) h))

theorem monomial_ne (m : ℕ) (i : Fin m × Fin 2) : monomial W m i ≠ 0 :=
  (monomial_independent W m).ne_zero i

theorem monomial_order (m : ℕ) (i : Fin m × Fin 2) :
    order W (monomial W m i) = monomialOrder i := by
  let x := AdjoinRoot.of W.polynomial (X : k[X])
  let y := AdjoinRoot.root W.polynomial
  have xorder : order W x = 2 := by
    change (Algebra.norm k[X] (algebraMap k[X] W.CoordinateRing X)).natDegree = 2
    rw [Algebra.norm_algebraMap,natDegree_X_pow]
    simpa using Module.finrank_eq_card_basis (Affine.CoordinateRing.basis W)
  have yorder : order W y = 3 := by
    have eq : y = (0:k[X]) • (1:W.CoordinateRing) + (1:k[X]) • Affine.CoordinateRing.mk W Y := by simp [y]
    apply natDegree_eq_of_degree_eq_some
    change weight W y = 3
    rw [eq,weight,Affine.CoordinateRing.degree_norm_smul_basis]
    simp
  have nx : x ≠ 0 := fun h ↦ by simp [h,order,norm_zero] at xorder
  have ny : y ≠ 0 := fun h ↦ by simp [h,order,norm_zero] at yorder
  rw [monomial,Affine.CoordinateRing.basisMonomials_apply]
  change order W (x^i.1.val * y^i.2.val) = _
  rw [order_mul W (pow_ne_zero _ nx) (pow_ne_zero _ ny),order_pow,order_pow,xorder,yorder]
  dsimp only [monomialOrder]
  omega

theorem monomialOrder_injective (m : ℕ) : Function.Injective (@monomialOrder m) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have hb := b.isLt
  have hd := d.isLt
  dsimp only [monomialOrder] at h
  apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega

theorem monomialOrder_le {m : ℕ} (i : Fin m × Fin 2) : monomialOrder i ≤ 2*m+1 := by
  have h := i.1.isLt
  have j := i.2.isLt
  dsimp only [monomialOrder]
  omega

end DimensionGrowth.WeierstrassPole
