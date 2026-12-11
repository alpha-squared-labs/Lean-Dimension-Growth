/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianNormSums
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! Projective isotropic lines of a diagonal Hermitian form. The
denominator counts all nonzero vectors on each extension-field line. -/

@[expose] public noncomputable section
open Module
open scoped Classical LinearAlgebra.Projectivization
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

omit [Fintype k] [Fintype E] in
theorem hermitianDiagonalValue_smul {n : ℕ} (a : Vec k n) (x : Vec E n) (c : E) :
    hermitianDiagonalValue a (c • x)=Algebra.norm k c*hermitianDiagonalValue a x := by
  simp only [hermitianDiagonalValue,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

def hermitianDiagonalIsotropicLines {n : ℕ} (a : Vec k n) (E : Type) [Field E] [Algebra k E] : ℕ :=
  Nat.card {p : ℙ E (Vec E n) // hermitianDiagonalValue a p.rep=0}

/-- The nonzero isotropic vectors of a norm-homogeneous function
form extension-field scalar orbits of size |E|-1. -/
theorem hermitianHomogeneous_vectorLineCount {n : ℕ} (Q : Vec E n → k) (qzero : Q 0=0)
    (hscale : ∀ (x : Vec E n) (c : E),Q (c • x)=Algebra.norm k c*Q x) :
    (Finset.univ.filter (fun x : Vec E n ↦ Q x=0)).card=
      Nat.card {p : ℙ E (Vec E n) // Q p.rep=0}*(Fintype.card E-1)+1 := by
  let P := {p : ℙ E (Vec E n) // Q p.rep=0}
  let Z := {x : Vec E n // Q x=0}
  let z₀ : Z := ⟨0,qzero⟩
  let vector (p : P) (u : Eˣ) : Z := ⟨(u:E) • p.val.rep,by rw [hscale,p.2,mul_zero]⟩
  have nv (p : P) (u : Eˣ) : (vector p u).val≠0 := smul_ne_zero u.ne_zero p.val.rep_ne_zero
  let f : P × Eˣ → {x : Z // x≠z₀} := fun ⟨p,u⟩ ↦ ⟨vector p u,fun eq ↦ nv p u (congrArg Subtype.val eq)⟩
  have tag (p : P) (u : Eˣ) : Projectivization.mk E (vector p u).val (nv p u)=p.val :=
    ((Projectivization.mk_eq_mk_iff E _ _ _ _).mpr ⟨u,rfl⟩).trans p.val.mk_rep
  have inject : Function.Injective f := by
    rintro ⟨p,u⟩ ⟨s,v⟩ eq
    have h : (vector p u).val=(vector s v).val := congrArg (fun z : {x : Z // x≠z₀} ↦ z.val.val) eq
    have proj : Projectivization.mk E (vector p u).val (nv p u)=Projectivization.mk E (vector s v).val (nv s v) :=
      (Projectivization.mk_eq_mk_iff E _ _ _ _).mpr ⟨1,(one_smul _ _).trans h.symm⟩
    have ps : p=s := Subtype.ext ((tag p u).symm.trans (proj.trans (tag s v)))
    subst s
    have units : u=v := Units.ext ((smul_left_injective E p.val.rep_ne_zero) h)
    exact congrArg (p,·) units
  have surj : Function.Surjective f := by
    intro y
    let x := y.val.val
    have nz : x≠0 := fun eq ↦ y.2 (Subtype.ext eq)
    let p := Projectivization.mk E x nz
    obtain ⟨u,rep⟩ := (Projectivization.mk_eq_mk_iff E x p.rep nz p.rep_ne_zero).mp p.mk_rep.symm
    have iso : Q p.rep=0 := by
      have z : Q ((u:E) • p.rep)=0 := rep.symm ▸ y.val.2
      rw [hscale] at z
      exact (mul_eq_zero.mp z).resolve_left (Algebra.norm_ne_zero_iff.mpr u.ne_zero)
    exact ⟨(⟨p,iso⟩,u),Subtype.ext (Subtype.ext rep)⟩
  have orbit := Nat.card_congr (Equiv.ofBijective f ⟨inject,surj⟩)
  have all := Nat.card_congr (Equiv.optionSubtypeNe z₀)
  rw [Nat.card_prod,Nat.card_units,Nat.card_eq_fintype_card (α:=E)] at orbit
  let := Fintype.ofFinite {x : Z // x≠z₀}
  rw [Nat.card_eq_fintype_card,Fintype.card_option,←Nat.card_eq_fintype_card,←orbit] at all
  change _=Nat.card P*(Fintype.card E-1)+1
  rw [all,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem determinantHermitian_vectorLineCount {n : ℕ} (a : Vec k n) :
    (Finset.univ.filter (fun x : Vec E n ↦ hermitianDiagonalValue a x=0)).card=
      hermitianDiagonalIsotropicLines a E*(Fintype.card E-1)+1 :=
  hermitianHomogeneous_vectorLineCount _ (by simp [hermitianDiagonalValue]) (hermitianDiagonalValue_smul a)

theorem determinantHermitian_isotropicLineFormula {n : ℕ} (degree : finrank k E=2) (ψ : AddChar k ℂ)
    (nt : ψ≠1) (a : Vec k n) :
    let q : ℂ := Fintype.card k
    q*((hermitianDiagonalIsotropicLines a E:ℂ)*(q^2-1)+1)=
      (q^2)^n+(q-1)*(∏ i,if a i=0 then q^2 else -q) := by
  intro q
  have count := determinantHermitian_zeroVectors (E:=E) degree ψ nt a
  have size := (Module.card_eq_pow_finrank (K:=k) (V:=E)).trans (by rw [degree])
  rw [determinantHermitian_vectorLineCount,Nat.cast_add,Nat.cast_mul,Nat.cast_sub Fintype.card_pos,
    Nat.cast_one,size,Nat.cast_pow] at count
  exact count

/-- The four projective line counts of a diagonal ternary form, including
its radical. The rank is the number of nonzero diagonal coefficients. -/
theorem determinantHermitian_ternaryIsotropicLines (degree : finrank k E=2) (ψ : AddChar k ℂ)
    (nt : ψ≠1) (a : Vec k 3) :
    let q := Fintype.card k
    let r := (Finset.univ.filter (fun i ↦ a i≠0)).card
    hermitianDiagonalIsotropicLines a E=if r=3 then q^3+1 else if r=2 then q^3+q^2+1
      else if r=1 then q^2+1 else q^4+q^2+1 := by
  intro q r
  let N := if r=3 then q^3+1 else if r=2 then q^3+q^2+1 else if r=1 then q^2+1 else q^4+q^2+1
  suffices eq : (hermitianDiagonalIsotropicLines a E:ℂ)=(N:ℂ) by exact_mod_cast eq
  have two : 2≤q := Fintype.one_lt_card
  have sq : 1<q^2 := lt_of_lt_of_le (by decide : 1<2^2) (Nat.pow_le_pow_left two 2)
  have coeff : (q:ℂ)*((q:ℂ)^2-1)≠0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) <|
    sub_ne_zero.mpr (by exact_mod_cast sq.ne')
  apply mul_left_cancel₀ coeff
  have formula := determinantHermitian_isotropicLineFormula (E:=E) degree ψ nt a
  change (q:ℂ)*(_*((q:ℂ)^2-1)+1)=(q^2)^3+(q-1)*_ at formula
  rw [Fin.prod_univ_three] at formula
  have support : r=∑ i : Fin 3,if a i≠0 then 1 else 0 := by rw [Finset.sum_boole]; rfl
  rw [Fin.sum_univ_three] at support
  dsimp only [N]
  rw [support]
  by_cases z₀ : a 0=0 <;> by_cases z₁ : a 1=0 <;> by_cases z₂ : a 2=0
  all_goals simp [z₀,z₁,z₂,q,-mul_eq_mul_left_iff] at formula ⊢
  all_goals linear_combination formula

end DimensionGrowth
