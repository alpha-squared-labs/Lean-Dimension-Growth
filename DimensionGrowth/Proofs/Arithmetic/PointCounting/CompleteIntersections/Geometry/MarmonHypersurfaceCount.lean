/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonPlaneCurve
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.FiniteFieldHyperplanePencils
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.GenericHyperplaneBertini
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.FiniteFieldPlaneCurveCount
import StacksFrontier.RingTheory.Polynomial.StepanovBound

/-! Counting affine hypersurfaces over the given finite field by a
pencil of parallel hyperplanes defined over that field. -/

@[expose] public noncomputable section

open MvPolynomial
namespace DimensionGrowth.Marmon

/-- The original affine point count is the sum over the intercepts
in any fixed pencil with coefficients in the ground field. -/
theorem parallelPencil_count {k : Type} [Field k] [Fintype k] {n : ℕ}
    (w : Vec k n) (F : Poly k (n+1)) :
    ({x | eval x F = 0} : Set _).ncard =
      ∑ t : k, ({y | eval y (parallelHyperplaneSlice w t F) = 0} : Set _).ncard := by
  classical
  let V := {x : Vec k (n+1) | eval x F = 0}
  let U (t : k) := {y : Vec k n | eval y (parallelHyperplaneSlice w t F) = 0}
  let f (z : (t : k) × U t) : V := ⟨Fin.cons (z.1 + eval z.2.val (linForm w)) z.2.val,
    (parallelHyperplaneSlice_eval w z.1 F _).symm.trans z.2.property⟩
  have inj : Function.Injective f := by
    rintro ⟨t,⟨x,hx⟩⟩ ⟨u,⟨y,hy⟩⟩ eq
    have coord := congrArg Subtype.val eq
    have xy : x = y := funext fun i ↦ by simpa [f] using congrFun coord i.succ
    subst y
    have tu : t = u := by simpa [f] using congrFun coord 0
    subst u
    rfl
  have onto : Function.Surjective f := by
    rintro ⟨x,hx⟩
    let t := x 0 - eval (Fin.tail x) (linForm w)
    have back : Fin.cons (t + eval (Fin.tail x) (linForm w)) (Fin.tail x) = x := by
      rw [show t + eval (Fin.tail x) (linForm w) = x 0 by dsimp only [t]; abel, Fin.cons_self_tail]
    have mem : Fin.tail x ∈ U t := (parallelHyperplaneSlice_eval w t F _).trans ((congrArg (fun v ↦ eval v F) back).trans hx)
    exact ⟨⟨t,⟨Fin.tail x,mem⟩⟩,Subtype.ext back⟩
  have eq := Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)
  simpa only [Nat.card_sigma, Nat.card_coe_set_eq] using eq.symm

/-- A uniform lower Lang–Weil estimate for geometrically integral
affine hypersurfaces. The base case is the Stepanov bound, and all
higher-dimensional pencils are chosen over the original finite field. -/
theorem integralAffineHypersurface_lower (n d : ℕ) (hd : 2 ≤ d) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k] (F : Poly k (n+2)),
      F.totalDegree = d → Irreducible (geometric F) →
      let q := residueSize k
      q^(n+1) ≤ (({x | eval x F = 0} : Set _).ncard : ℝ) + C*q^n*√q := by
  classical
  induction n with
  | zero =>
    obtain ⟨A,lower⟩ := exists_card_zeroSet_ge_of_absolutelyIrreducible.{0} d
    refine ⟨|A|, abs_nonneg _, ?_⟩
    intro k _ _ F deg irr q
    have h := lower k F deg.le irr
    change q - A * √q ≤ _ at h
    simp only [zero_add, pow_one, pow_zero, mul_one]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self A) (Real.sqrt_nonneg q)]
  | succ n ih =>
    obtain ⟨C,hC,prev⟩ := ih
    obtain ⟨D,test⟩ := finiteFieldGenericHyperplane_test (n+2) d (by omega)
    refine ⟨C+D+1, by positivity, ?_⟩
    intro k _ _ F deg irr q
    let N := (({x | eval x F = 0} : Set _).ncard : ℝ)
    have pos : 1 ≤ q := by change 1 ≤ (Fintype.card k : ℝ); exact_mod_cast Fintype.card_pos (α := k)
    have one : 1 ≤ √q := Real.one_le_sqrt.mpr pos
    by_cases large : D < Fintype.card k
    · obtain ⟨P,nz,cap,good⟩ := test k F deg.le ((genericHyperplaneSlice_totalDegree F).trans deg)
        (genericHyperplaneSlice_irreducible (by omega) irr)
      obtain ⟨w,bad,nb,avoid⟩ := finiteFieldPencil_avoid P nz cap large
      let M (t : k) : ℝ := ({y | eval y (parallelHyperplaneSlice w t F) = 0} : Set _).ncard
      have fibre (t : k) :
          q^(n+1) ≤ M t + C*q^n*√q + (if t ∈ bad then q^(n+1) else 0) := by
        by_cases banned : t ∈ bad
        · rw [ite_eq_left banned]
          have : 0 ≤ M t := Nat.cast_nonneg _
          linarith [show 0 ≤ C*q^n*√q by positivity]
        · rw [ite_eq_right banned, add_zero]
          obtain ⟨degi,irri⟩ := good (Fin.cons t w) (avoid t banned)
          exact prev k _ (by simpa using degi) (by simpa using irri)
      have sum := Finset.sum_le_sum (s := (Finset.univ : Finset k)) (fun t _ ↦ fibre t)
      have all : (∑ t, M t) = N := by
        dsimp only [M,N]
        exact_mod_cast (parallelPencil_count w F).symm
      have lost : (∑ t : k, if t ∈ bad then q^(n+1) else 0) = bad.card * q^(n+1) := by
        rw [Finset.sum_ite_mem]
        simp
      simp only [Finset.sum_add_distrib, all, lost, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum
      change q * q^(n+1) ≤ N + q * (C*q^n*√q) + (bad.card : ℝ)*q^(n+1) at sum
      have badBound : (bad.card : ℝ) * q^(n+1) ≤ (D : ℝ)*q^(n+1)*√q :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast nb : (bad.card : ℝ) ≤ D) (by positivity)).trans
          (le_mul_of_one_le_right (by positivity) one)
      change q^((n+1)+1) ≤ N + (C+D+1)*q^(n+1)*√q
      rw [pow_succ, pow_succ q n]
      rw [pow_succ q n] at sum badBound
      nlinarith only [sum,badBound,show 0 ≤ q^n*q*√q by positivity]
    · have small : q ≤ (D : ℝ) := by
        change (Fintype.card k : ℝ) ≤ D
        exact_mod_cast le_of_not_gt large
      have cap : q ≤ (C+D+1) * √q := small.trans <| le_trans (by linarith)
        (le_mul_of_one_le_right (by positivity) one)
      change q^((n+1)+1) ≤ N + (C+D+1)*q^(n+1)*√q
      have hN : 0 ≤ N := Nat.cast_nonneg _
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ q^(n+1)),hN]

/-- The two-sided estimate over all finite fields has one constant for
a fixed ambient dimension and polynomial degree. -/
theorem integralAffineHypersurface_count (n d : ℕ) (hd : 2 ≤ d) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k] (F : Poly k (n+2)),
      F.totalDegree = d → Irreducible (geometric F) →
      let q := residueSize k
      |(({x | eval x F = 0} : Set _).ncard : ℝ) - q^(n+1)| ≤ C*q^n*√q := by
  obtain ⟨A,hA,lower⟩ := integralAffineHypersurface_lower n d hd
  obtain ⟨B,T,hB,hT,upper⟩ := finiteFieldHypersurfaceCount (n+1) d (by omega) hd
  let C := A+B+T^2
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro k _ _ F deg irr q
  let N := (({x | eval x F = 0} : Set _).ncard : ℝ)
  have one : 1 ≤ q := by change 1 ≤ (Fintype.card k : ℝ); exact_mod_cast Fintype.card_pos (α := k)
  have sq : 1 ≤ √q := Real.one_le_sqrt.mpr one
  have cA : A ≤ C := by dsimp only [C]; linarith [sq_nonneg T]
  have cB : B ≤ C := by dsimp only [C]; linarith [sq_nonneg T]
  have scale : 0 ≤ q^n*√q := by positivity
  apply abs_le.mpr
  constructor
  · have l : q^(n+1) ≤ N+A*q^n*√q := lower k F deg irr
    linarith [mul_le_mul_of_nonneg_right cA scale, mul_assoc A (q^n) (√q), mul_assoc C (q^n) (√q)]
  · by_cases large : T ≤ q
    · have h := (upper k large F deg irr).2
      have ex : q^(((n+1 : ℕ) : ℝ)-1/2) = q^n*√q := by
        rw [Nat.cast_add, Nat.cast_one, show (n:ℝ)+1-1/2 = n+1/2 by ring, Real.rpow_add (by positivity),
          Real.rpow_natCast, Real.sqrt_eq_rpow]
      change N ≤ q^(n+1) + B*q^(((n+1 : ℕ) : ℝ)-1/2) at h
      rw [ex] at h
      linarith [mul_le_mul_of_nonneg_right cB scale, mul_assoc C (q^n) (√q)]
    · have total : N ≤ q^(n+2) := by
        have bound := ({x | eval x F = 0} : Set _).ncard_le_card
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at bound
        change (({x | eval x F = 0} : Set _).ncard : ℝ) ≤ (Fintype.card k : ℝ)^(n+2)
        exact_mod_cast bound
      have tsq : q^2 ≤ T^2 := pow_le_pow_left₀ (by positivity) (le_of_not_ge large) _
      have ct : T^2 ≤ C := by dsimp only [C]; linarith
      have cs : 0 ≤ C := cA.trans' hA
      have weak : q^2 ≤ C*√q := (tsq.trans ct).trans (le_mul_of_one_le_right cs sq)
      rw [pow_add] at total
      nlinarith only [total,mul_le_mul_of_nonneg_left weak (by positivity : 0 ≤ q^n),show 0 ≤ q^(n+1) by positivity]

end DimensionGrowth.Marmon
