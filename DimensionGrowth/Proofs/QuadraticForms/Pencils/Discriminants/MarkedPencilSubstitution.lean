/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic

/-! In the chart of hyperplanes through a marked point one replaces one
coordinate by zT+w. This substitution is invertible off z. A primitive
equation acquires no factor on the divisor z=0 if f(w) is nonzero there. -/

public noncomputable section
open Polynomial
namespace DimensionGrowth

/-- A linear substitution with prime (possibly nonunit) slope preserves
irreducibility if its constant specialization does not vanish modulo that
prime. The coefficient ring may itself contain the other slope variables. -/
theorem irreducible_comp_primeSlope {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (f : Polynomial R) (irr : Irreducible f) (z w : R) (prime : Prime z) (avoid : ¬z ∣ f.eval w) :
    Irreducible (f.comp (C z*X+C w)) := by
  classical
  by_cases df : f.natDegree=0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero df,C_comp]
    rwa [←Polynomial.eq_C_of_natDegree_eq_zero df]
  let T := C z*X+C w
  let g := f.comp T
  have prim := irr.isPrimitive df
  have primitive : g.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro a ha
    by_contra nu
    have nt : T.natDegree=1 := natDegree_linear prime.ne_zero
    have ng : g≠0 := fun zero ↦ df (by
      have d := Polynomial.natDegree_comp (p:=f) (q:=T)
      change g.natDegree = f.natDegree*T.natDegree at d
      simpa only [zero,natDegree_zero,nt,mul_one,eq_comm] using d)
    obtain ⟨b,ib,ba⟩ := WfDvdMonoid.exists_irreducible_factor nu (fun zero ↦ ng (by
      rw [zero,Polynomial.C_0,zero_dvd_iff] at ha
      exact ha))
    have multiple := (map_dvd (C : R →+* Polynomial R) ba).trans ha
    by_cases bz : b ∣ z
    · apply avoid
      have zb := (ib.associated_of_dvd prime.irreducible bz).symm.dvd
      have ev := (C_dvd_iff_dvd_coeff b g).mp multiple 0
      rw [coeff_zero_eq_eval_zero,show g=f.comp T from rfl,eval_comp] at ev
      simpa [T] using zb.trans ev
    · let I := Ideal.span ({b} : Set R)
      let _ : I.IsPrime := (Ideal.span_singleton_prime ib.ne_zero).mpr ib.prime
      let φ := Ideal.Quotient.mk I
      have test (x : R) : φ x=0 ↔ b∣x := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
      have nz : φ z≠0 := fun h ↦ bz ((test z).mp h)
      have van : g.map φ=0 := by
        ext j
        rw [coeff_map,coeff_zero]
        exact (test _).mpr ((C_dvd_iff_dvd_coeff b g).mp multiple j)
      have eq : (f.map φ).comp (C (φ z)*X+C (φ w))=0 := by
        simpa only [g,T,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_mul,map_C,map_X] using van
      have ng : (C (φ z)*X+C (φ w)).natDegree=1 := natDegree_linear nz
      have null := (Polynomial.comp_eq_zero_iff.mp eq).resolve_right (by
        rintro ⟨_,zero⟩
        have h := congrArg Polynomial.natDegree zero
        rw [ng,natDegree_C] at h
        contradiction)
      apply ib.not_isUnit (isPrimitive_iff_isUnit_of_C_dvd.mp prim _ ?_)
      apply (C_dvd_iff_dvd_coeff ..).mpr
      intro j
      apply (test _).mp
      rw [←Polynomial.coeff_map,null,coeff_zero]
  let L := FractionRing R
  let φ := algebraMap R L
  let _ := invertibleOfNonzero ((map_ne_zero_iff φ (IsFractionRing.injective R L)).mpr prime.ne_zero)
  have irL : Irreducible (f.map φ) := (prim.irreducible_iff_irreducible_map_fraction_map (K:=L)).mp irr
  apply (primitive.irreducible_iff_irreducible_map_fraction_map (K:=L)).mpr
  change Irreducible ((f.comp (C z*X+C w)).map φ)
  rw [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_mul,map_C,map_X,map_C]
  exact (MulEquiv.irreducible_iff (Polynomial.algEquivCMulXAddC (φ z) (φ w)).toMulEquiv).mpr irL

end DimensionGrowth
