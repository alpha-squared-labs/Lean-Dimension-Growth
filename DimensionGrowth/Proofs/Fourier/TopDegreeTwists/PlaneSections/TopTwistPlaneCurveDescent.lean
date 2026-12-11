/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistCurveProjectionFibres
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-! Descent of a geometric irreducible plane equation over a finite field.
If its normalized equation moves under Frobenius, all original-field
points lie on a distinct conjugate curve of the same degree. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k]

/-- A geometric irreducible plane equation descends up to a scalar,
or Frobenius takes its whole geometric zero set to a distinct curve. -/
theorem planeEquation_frobeniusAlternative (P : Poly (Alg k) 2) (ir : Irreducible P) {D : ℕ}
    (deg : P.totalDegree ≤ D) :
    (∃ G : Poly k 2, Irreducible (geometric G) ∧ G.totalDegree≤D ∧
      ∀ x : Vec (Alg k) 2, eval x (geometric G)=0 ↔ eval x P=0) ∨
    (∃ Q : Poly (Alg k) 2, Irreducible Q ∧ Q.totalDegree≤D ∧ ¬ P ∣ Q ∧
      ∀ x : Vec (Alg k) 2, eval x P=0 →
        eval (extendVec (FiniteField.frobeniusAlgEquivOfAlgebraic k (Alg k)).toRingHom x) Q=0) := by
  classical
  obtain ⟨m,hm⟩ := exists_coeff_ne_zero ir.ne_zero
  let c := P.coeff m
  let A := C c⁻¹*P
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k (Alg k)
  let σP := mapEquiv (Fin 2) σ.toRingEquiv
  have ia : Irreducible A := (irreducible_isUnit_mul ((inv_ne_zero hm).isUnit.map C)).mpr ir
  have ac : A.coeff m=1 := by simp only [A,coeff_C_mul,c,inv_mul_cancel₀ hm]
  have ac' : (σP A).coeff m=1 := by
    change (map σ.toRingEquiv.toRingHom A).coeff m=1
    rw [coeff_map,ac,map_one]
  have degA : A.totalDegree≤D :=
    (totalDegree_mul (C c⁻¹) P).trans (by simpa using deg)
  have van (x : Vec (Alg k) 2) : eval x A=0 ↔ eval x P=0 := by
    simp [A,eval_C,inv_ne_zero hm,c]
  by_cases fixed : σP A=A
  · left
    have desc : A∈Set.range (map (σ:=Fin 2) (algebraMap k (Alg k))) := by
      apply mem_range_map_iff_coeffs_subset.mpr
      intro t ht
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      apply (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (K:=k) (A.coeff i)).mp
      have eq := congrArg (fun f : Poly (Alg k) 2 ↦ f.coeff i) fixed
      change (map σ.toRingEquiv.toRingHom A).coeff i=A.coeff i at eq
      rwa [coeff_map] at eq
    obtain ⟨G,hG⟩ := desc
    change geometric G=A at hG
    refine ⟨G,hG ▸ ia,?_,fun x ↦ hG ▸ van x⟩
    rw [←hG] at degA
    simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using degA
  · right
    have irrQ : Irreducible (σP A) := (MulEquiv.irreducible_iff σP.toMulEquiv).mpr ia
    refine ⟨σP A,irrQ,?_,?_,?_⟩
    · change (map σ.toRingEquiv.toRingHom A).totalDegree≤D
      rwa [totalDegree,support_map_of_injective A (f:=σ.toRingEquiv.toRingHom) σ.injective]
    · intro div
      have mul : C c*A=P := by
        rw [show A=C c⁻¹*P from rfl,←mul_assoc,←map_mul,mul_inv_cancel₀ hm,map_one,one_mul]
      have adiv : A ∣ σP A := dvd_trans (mul ▸ dvd_mul_left A (C c)) div
      obtain ⟨u,eq⟩ := ia.associated_of_dvd irrQ adiv
      obtain ⟨t,_,hu⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
      have scale : C t*A=σP A := by rw [mul_comm,←hu]; exact eq
      have te := congrArg (fun f : Poly (Alg k) 2 ↦ f.coeff m) scale
      rw [coeff_C_mul,ac,ac',mul_one] at te
      exact fixed (by simpa [te] using scale.symm)
    · intro x hx
      have eq := MvPolynomial.map_eval σ.toRingEquiv.toRingHom x A
      rw [(van x).mpr hx,map_zero] at eq
      exact eq.symm

/-- Either the geometric curve has an absolutely irreducible ground
equation, or a distinct geometric irreducible curve of the same degree
contains every ground-field point on it. -/
theorem topTwistPlaneCurveDescent (P : Poly (Alg k) 2) (ir : Irreducible P) {D : ℕ}
    (deg : P.totalDegree ≤ D) :
    (∃ G : Poly k 2, Irreducible (geometric G) ∧ G.totalDegree≤D ∧
      ∀ x : Vec (Alg k) 2, eval x (geometric G)=0 ↔ eval x P=0) ∨
    (∃ Q : Poly (Alg k) 2, Irreducible Q ∧ Q.totalDegree≤D ∧ ¬ P ∣ Q ∧
      ∀ x : Vec k 2, eval (extendVec (algebraMap k (Alg k)) x) P=0 →
        eval (extendVec (algebraMap k (Alg k)) x) Q=0) := by
  apply (planeEquation_frobeniusAlternative P ir deg).imp_right
  rintro ⟨Q, irr, degree, proper, moves⟩
  refine ⟨Q, irr, degree, proper, fun x hx ↦ ?_⟩
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k (Alg k)
  have fixed : extendVec σ.toRingHom (extendVec (algebraMap k (Alg k)) x) =
      extendVec (algebraMap k (Alg k)) x := funext fun i ↦ σ.commutes (x i)
  exact fixed ▸ moves _ hx

end DimensionGrowth
