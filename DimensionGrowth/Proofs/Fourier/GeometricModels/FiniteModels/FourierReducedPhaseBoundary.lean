/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteFlatPhaseBoundary
import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.Separable

/-! Removing repeated factors of the residual phase divisor on a dense
open in the original parameter component. The two divisibilities descend
together, so they identify the support after arbitrary base change. -/
@[expose] public noncomputable section
open Polynomial UniqueFactorizationMonoid
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem fieldReducedPhase {K : Type} [Field K] (g : Polynomial K) (nz : g ≠ 0)
    (good : (g.natDegree.factorial : K) ≠ 0) :
    ∃ q : Polynomial K, q.Monic ∧ q.Separable ∧ q ∣ g ∧ ∃ n : ℕ, g ∣ q^n := by
  classical
  let q := radical g
  have sq : Squarefree q := squarefree_radical
  have div : q ∣ g := radical_dvd_self
  have sep : q.Separable := by
    apply isCoprime_of_irreducible_dvd (sq.ne_zero ·.1)
    intro p irr divides both
    have lim := natDegree_le_of_dvd (divides.trans div) nz
    obtain ⟨a,eq⟩ := divides
    have nn := Nat.dvd_factorial irr.natDegree_pos lim
    have pn : (p.natDegree : K) ≠ 0 := by
      obtain ⟨k,h⟩ := nn
      intro zero
      exact good (by rw [h,Nat.cast_mul,zero,zero_mul])
    have sp := irr.separable_of_natCast_natDegree_ne_zero pn
    have da : p ∣ a := by
      rw [eq,derivative_mul,dvd_add_left (dvd_mul_right p _)] at both
      exact sp.dvd_of_dvd_mul_left both
    exact irr.not_isUnit (sq p (eq ▸ mul_dvd_mul_left p da))
  let e := associated_normalize q
  obtain ⟨n,power⟩ := exists_dvd_radical_self_pow nz
  exact ⟨normalize q, monic_normalize radical_ne_zero, e.separable sep,
    e.dvd'.trans div, n, power.trans (e.pow_pow (n:=n)).dvd⟩

private theorem fractionPolynomialsOnOpen {R : Type} [CommRing R] [IsDomain R]
    {m : ℕ} (F : Fin m → Polynomial (FractionRing R)) :
    ∃ c : R, c ≠ 0 ∧ ∃ j : Localization.Away c →+* FractionRing R,
      Function.Injective j ∧ j.comp (algebraMap R _) = algebraMap R _ ∧
      ∀ i, ∃ a : Polynomial (Localization.Away c), a.map j = F i := by
  classical
  let K := FractionRing R
  let ι := algebraMap R K
  have inj := IsFractionRing.injective R K
  have clear (i : Fin m) : ∃ d : R, d ≠ 0 ∧ ∃ a : Polynomial R, a.map ι = C (ι d) * F i := by
    obtain ⟨d,mem,h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) (F i)
    rw [← IsScalarTower.algebraMap_smul K d (F i), Polynomial.smul_eq_C_mul] at h
    exact ⟨d,nonZeroDivisors.ne_zero mem,_,h⟩
  choose d dn a eq using clear
  let c := ∏ i, d i
  have cn : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ dn i)
  let S := Localization.Away c
  let η := algebraMap R S
  have cu : IsUnit (ι c) := (by simpa only [map_zero] using inj.ne cn : ι c ≠ 0).isUnit
  let j : S →+* K := IsLocalization.Away.lift c cu
  have agree : j.comp η = ι := IsLocalization.Away.lift_comp ..
  have ji : Function.Injective j := IsLocalization.injective_of_map_algebraMap_zero (M:=Submonoid.powers c) S j
    (fun r h ↦ by
      have z : ι r = 0 := (DFunLike.congr_fun agree r).symm.trans h
      rw [inj.eq_iff.mp (z.trans ι.map_zero.symm),map_zero])
  refine ⟨c,cn,j,ji,agree,fun i ↦ ?_⟩
  have u : IsUnit (η (d i)) :=
    IsLocalization.Away.isUnit_of_dvd c (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  refine ⟨C (↑u.unit⁻¹ : S) * (a i).map η,?_⟩
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map,agree,eq,←mul_assoc,←C_mul]
  have cancel : j (↑u.unit⁻¹ : S) * ι (d i) = 1 := by
    rw [← DFunLike.congr_fun agree (d i)]
    change j (↑u.unit⁻¹ : S) * j (η (d i)) = 1
    rw [←map_mul,IsUnit.val_inv_mul,map_one]
  rw [cancel,C_1,one_mul]

/-- If the residue characteristic is zero or exceeds the phase degree, the
possibly nonreduced divisor has the support of a finite étale root scheme
on a dense principal open. This includes a constant nonzero equation,
whose geometric zero set is empty. -/
theorem phaseBoundary_reducedEtaleOnOpen {R : Type} [CommRing R] [IsDomain R]
    (g : Polynomial R) (nz : g ≠ 0) (good : (g.natDegree.factorial : R) ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ ∃ q : Polynomial (Localization.Away c),
      q.Monic ∧ q.Separable ∧ q.natDegree ≤ g.natDegree ∧ q ∣ g.map (algebraMap R _) ∧
      (∃ n : ℕ, g.map (algebraMap R _) ∣ q^n) ∧
      Module.Finite (Localization.Away c) (AdjoinRoot q) ∧ Algebra.Etale (Localization.Away c) (AdjoinRoot q) := by
  classical
  let K := FractionRing R
  let ι := algebraMap R K
  let G := g.map ι
  have inj := IsFractionRing.injective R K
  have gn : G ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr nz
  have gd : G.natDegree = g.natDegree := natDegree_map_eq_of_injective inj g
  have hg : (G.natDegree.factorial : K) ≠ 0 := by
    rw [gd,←map_natCast ι]
    simpa only [map_zero] using inj.ne good
  obtain ⟨Q,mon,⟨a,b,bez⟩,⟨t,h₁⟩,n,⟨w,h₂⟩⟩ := fieldReducedPhase G gn hg
  let F : Fin 5 → Polynomial K := ![Q,a,b,t,w]
  obtain ⟨c,cn,j,ji,agree,all⟩ := fractionPolynomialsOnOpen F
  let S := Localization.Away c
  let η := algebraMap R S
  obtain ⟨q,hq : q.map j = Q⟩ := all 0
  obtain ⟨A,ha : A.map j = a⟩ := all 1
  obtain ⟨B,hb : B.map j = b⟩ := all 2
  obtain ⟨T,ht : T.map j = t⟩ := all 3
  obtain ⟨W,hw : W.map j = w⟩ := all 4
  have mono : q.Monic := ji.monic_map_iff.mpr (hq ▸ mon)
  have sep : q.Separable := by
    refine ⟨A,B,Polynomial.map_injective j ji ?_⟩
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_one,←derivative_map,ha,hb,hq,bez]
  have mapped : (g.map η).map j = G := by rw [Polynomial.map_map,agree]
  refine ⟨c,cn,q,mono,sep,?_,⟨T,Polynomial.map_injective j ji ?_⟩,
    ⟨n,W,Polynomial.map_injective j ji ?_⟩,mono.finite_adjoinRoot,mono.etale_adjoinRoot_iff.mpr sep⟩
  · rw [← natDegree_map_eq_of_injective ji q,hq,←gd]
    exact natDegree_le_of_dvd ⟨t,h₁⟩ gn
  · rw [mapped,Polynomial.map_mul,hq,ht,h₁]
  · rw [Polynomial.map_pow,Polynomial.map_mul,mapped,hq,hw,h₂]

end DimensionGrowth.Fourier
