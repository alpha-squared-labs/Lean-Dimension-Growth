/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Combinatorics.Nullstellensatz

/-! A bounded binary restriction and the exceptional hyperplanes in the height and projection reductions. -/

public noncomputable section
open MvPolynomial
open scoped BigOperators

namespace DimensionGrowth

/-- The symmetric polar form evaluates to twice the given quadratic polynomial
on the diagonal. -/
structure QuadricPolar {k : Type*} [Field k] {n : ℕ} (F : Poly k n) where
  form : LinearMap.BilinForm k (Vec k n)
  symm : form.IsSymm
  diagonal (x : Vec k n) : form x x = 2*eval x F

theorem quadraticPolar_exists {k : Type*} [Field k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 2) : Nonempty (QuadricPolar F) := by
  obtain ⟨A, sym, _, diag⟩ := quadric_gradient hom
  exact ⟨⟨A.toBilin', Matrix.isSymm_toBilin'_iff_isSymm.mpr sym, fun x ↦
    (Matrix.toBilin'_apply' ..).trans (diag x)⟩⟩

/-- Polynomial representing a linear functional on the original coordinates. -/
def functionalPolynomial {k : Type*} [Field k] {n : ℕ} (l : Module.Dual k (Vec k n)) : Poly k n :=
  linForm (fun i ↦ l (Pi.single i 1))

theorem functionalPolynomial_hom {k : Type*} [Field k] {n : ℕ} (l : Module.Dual k (Vec k n)) :
    (functionalPolynomial l).IsHomogeneous 1 :=
  (homogeneousSubmodule (Fin n) k 1).sum_mem fun i _ ↦ (isHomogeneous_X k i).C_mul _

theorem eval_functionalPolynomial {k : Type*} [Field k] {n : ℕ}
    (l : Module.Dual k (Vec k n)) (x : Vec k n) : eval x (functionalPolynomial l) = l x := by
  classical
  have eq : ∑ i, x i • Pi.single i (1:k) = x := by
    ext j
    simp [Pi.single_apply, mul_ite]
  conv_rhs => rw [← eq]
  simp [functionalPolynomial, linForm, mul_comm]

/-- A nonzero polynomial of degree at most d has a nonzero value on
the integer grid with entries from zero through d. -/
theorem boundedPolynomialValue {k : Type*} [Field k] [CharZero k] {n d : ℕ} (F : Poly k n)
    (hn : F ≠ 0) (hd : F.totalDegree ≤ d) :
    ∃ u : Fin n → Fin (d+1), eval (fun i ↦ ((u i).val : k)) F ≠ 0 := by
  classical
  let T := Finset.univ.image (fun a : Fin (d+1) ↦ (a.val : k))
  have card : T.card = d+1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ eq ↦ Fin.ext (Nat.cast_injective eq))]
    simp
  by_contra! hz
  apply hn
  refine eq_zero_of_eval_zero_at_prod_finset F (fun _ ↦ T)
    (fun i ↦ card ▸ Nat.lt_succ_of_le ((F.degreeOf_le_totalDegree i).trans hd)) ?_
  intro x hx
  choose u _ hu using fun i ↦ Finset.mem_image.mp (hx i)
  exact (funext hu : (fun i ↦ ((u i).val : k)) = x) ▸ hz u

/-- The integer grid with entries zero, one and two tests a quadric. -/
theorem boundedQuadraticValue {k : Type*} [Field k] [CharZero k] {n : ℕ} (F : Poly k n)
    (hn : F ≠ 0) (hd : F.totalDegree ≤ 2) :
    ∃ u : Fin n → Fin 3, eval (fun i ↦ ((u i).val : k)) F ≠ 0 :=
  boundedPolynomialValue F hn hd

private theorem not_dvd_linear {k : Type*} [Field k] {n : ℕ} {F L : Poly k n}
    (hd : F.totalDegree = 2) (hL : L ≠ 0) (hl : L.totalDegree ≤ 1) : ¬ F ∣ L :=
  fun dvd ↦ by have := totalDegree_le_of_dvd_of_isDomain dvd hL; omega

/-- Select both directions from the integer grid {0,1,2}^n. All entries are
bounded before selecting the quadratic form. -/
theorem boundedQuadricPlane {k : Type*} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (hf : geoForm 2 F) (Q : QuadricPolar F) :
    ∃ u v : Fin n → Fin 3, let U := fun i ↦ ((u i).val : k)
      let V := fun i ↦ ((v i).val : k)
      eval U F ≠ 0 ∧ (Q.form U V)^2 - 4*eval U F*eval V F ≠ 0 := by
  have hir := hf.irreducible
  obtain ⟨u, ha⟩ := boundedQuadraticValue F hir.ne_zero hf.1.totalDegree_le
  let U := fun i ↦ ((u i).val : k)
  let a := eval U F
  let L := functionalPolynomial (Q.form U)
  have hom := functionalPolynomial_hom (Q.form U)
  have hL : L ≠ 0 := by
    intro zero
    have eq := eval_functionalPolynomial (Q.form U) U
    rw [show functionalPolynomial _ = L from rfl, zero, map_zero, Q.diagonal] at eq
    exact (mul_ne_zero (by norm_num) ha) eq.symm
  let P := L^2 - C (4*a)*F
  have hn : P ≠ 0 := by
    intro hz
    have dvd : F ∣ L^2 := ⟨C (4*a), (sub_eq_zero.mp hz).trans (mul_comm ..)⟩
    exact not_dvd_linear (hf.1.totalDegree hir.ne_zero) hL hom.totalDegree_le (hir.prime.dvd_of_dvd_pow dvd)
  have hd : P.totalDegree ≤ 2 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_pow ..).trans (by have hh : L.totalDegree ≤ 1 := hom.totalDegree_le; omega)
    · exact (hf.1.C_mul (4*a)).totalDegree_le
  obtain ⟨v, hv⟩ := boundedQuadraticValue P hn hd
  exact ⟨u, v, ha, by simpa [P,L,eval_functionalPolynomial,a,U,mul_assoc] using hv⟩

/-- The polynomial on the exceptional fibres is a product of two geometric
linear forms. Nonvanishing at one vector ensures neither factor is zero. -/
theorem quadric_not_dvd_binary_discriminant {k : Type*} [Field k] {n : ℕ}
    {F X Y : Poly k n} (hf : geoForm 2 F) (hX : X.IsHomogeneous 1) (hY : Y.IsHomogeneous 1)
    {d : k} (nonzero : X^2 - C d * Y^2 ≠ 0) :
    ¬ geometric F ∣ geometric (X^2 - C d * Y^2) := by
  let ι := algebraMap k (Alg k)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (ι d) (by decide : 0 < 2)
  let L := geometric X
  let M := C s * geometric Y
  have hl : L.IsHomogeneous 1 := hX.map ι
  have hm : M.IsHomogeneous 1 := (hY.map ι).C_mul _
  have fac : geometric (X^2-C d*Y^2) = (L+M)*(L-M) := by
    simp only [geometric, map_sub, map_pow, map_mul, map_C, L,M]
    rw [← hs, map_pow]
    ring
  have hn : (L+M)*(L-M) ≠ 0 := by
    rw [← fac]
    exact fun z ↦ nonzero ((MvPolynomial.map_injective ι ι.injective) (z.trans (map_zero _).symm))
  have hd := (hf.1.map ι).totalDegree hf.2.ne_zero
  rw [fac]
  intro dvd
  rcases hf.2.prime.dvd_or_dvd dvd with h | h
  · exact not_dvd_linear hd (left_ne_zero_of_mul hn) (hl.add hm).totalDegree_le h
  · exact not_dvd_linear hd (right_ne_zero_of_mul hn) (hl.sub hm).totalDegree_le h

end DimensionGrowth
