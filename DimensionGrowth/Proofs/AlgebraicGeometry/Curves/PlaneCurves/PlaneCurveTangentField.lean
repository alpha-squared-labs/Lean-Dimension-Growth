/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Arithmetic
public import TauCeti.RingTheory.Derivation.Quotient
public import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.Derivation.Algebraic
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

/-! The tangent derivation of an integral plane curve. In characteristic
zero the constants of a nonzero tangent derivation over an algebraically
closed ground field are precisely that ground field. -/

public noncomputable section
open MvPolynomial
open scoped Classical IntermediateField nonZeroDivisors
namespace DimensionGrowth

theorem curveField_derivation_constants {k L : Type} [Field k] [Field L] [CharZero k]
    [Algebra k L] [IsAlgClosed k] (trdeg : Algebra.trdeg k L ≤ 1) (D : Derivation k L L) (nz : D≠0)
    (z : L) (constant : D z=0) : ∃ c : k, algebraMap k L c=z := by
  have alg : IsAlgebraic k z := by
    by_contra trans
    let x : Unit → L := fun _ ↦ z
    have hi : AlgebraicIndependent k x := (algebraicIndependent_singleton_iff ()).mpr trans
    have basis := hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using trdeg)
    have algx := basis.isAlgebraic
    have hD : Set.EqOn D (0 : Derivation k L L) (Set.range x) := by
      rintro _ ⟨u, rfl⟩
      exact constant
    let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
    apply nz
    ext y
    exact D.apply_eq_zero_of_isAlgebraic (B := Algebra.adjoin k (Set.range x))
      (fun _ h ↦ Derivation.eqOn_adjoin hD h) (algx.isAlgebraic y)
  let _ : Algebra.IsAlgebraic k k⟮z⟯ := IntermediateField.isAlgebraic_adjoin_simple alg.isIntegral
  obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=k) (K:=k⟮z⟯)).2
    (IntermediateField.AdjoinSimple.gen k z)
  exact ⟨c,congrArg Subtype.val hc⟩

/-- The curve fraction field comes with its natural tangent derivation
and an exact kernel test for the evaluation of affine polynomials. -/
theorem planeCurve_tangentField {k : Type} [Field k] (F : Poly k 2) (irr : Irreducible F)
    (i j : Fin 2) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (φ : Poly k 2 →ₐ[k] L)
      (D : Derivation k L L), Algebra.trdeg k L ≤ 1 ∧ (∀ P, φ P=0 ↔ F∣P) ∧
      ∀ P, D (φ P)=φ ((pderiv j F)*(pderiv i P)-(pderiv i F)*(pderiv j P)) := by
  let R := Poly k 2
  let I : Ideal R := Ideal.span {F}
  let _ : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr (Irreducible.prime irr)
  let A := R ⧸ I
  let L := FractionRing A
  let q := Ideal.Quotient.mkₐ k I
  let h := IsScalarTower.toAlgHom k A L
  let φ := h.comp q
  let tangent : Derivation k R R := (pderiv j F) • (pderiv i) - (pderiv i F) • (pderiv j)
  let d := (Algebra.linearMap R A).compDer tangent
  have explicit (P : R) : tangent P=(pderiv j F)*(pderiv i P)-(pderiv i F)*(pderiv j P) := rfl
  have dF : tangent F=0 := by rw [explicit]; ring
  have stable (P : R) (hp : P∈I) : d P=0 := by
    obtain ⟨Q,rfl⟩ := Ideal.mem_span_singleton.mp hp
    change q (tangent (F*Q))=0
    rw [tangent.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,dF,map_zero,
      show q F=0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self F)]
    ring
  let dA : Derivation k A A := d.liftQuotient I stable
  let D : Derivation k L L := ((Algebra.linearMap A L).compDer dA).extendOfIsLocalization A⁰
  refine ⟨L,inferInstance,inferInstance,φ,D,?_,?_,?_⟩
  · have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_of_ne_zero irr.ne_zero)
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self F) : Ideal.Quotient.mk I F = 0)
    have ambient : ringKrullDim R = 2 := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
      norm_num
    change ringKrullDim A + 1 ≤ ringKrullDim R at drop
    rw [ambient, finiteType_dimension_eq_trdeg (k := k)] at drop
    have numeric : (Algebra.trdeg k A).toNat + 1 ≤ 2 := by exact_mod_cast drop
    have bound := (Cardinal.toNat_le_iff_of_lt_aleph0 1
      (trdeg_lt_aleph0_of_finiteType (R := k) (S := A))).mp (by omega : (Algebra.trdeg k A).toNat ≤ 1)
    let _ : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L A⁰
    rw [← trdeg_add_eq k A (A := L), trdeg_eq_zero (R := A) (A := L), add_zero]
    simpa using bound
  · intro P
    exact ((map_eq_zero_iff h (IsFractionRing.injective A L)).trans Ideal.Quotient.eq_zero_iff_mem).trans
      Ideal.mem_span_singleton
  · intro P
    change D (algebraMap A L (q P))=_
    rw [show D=_ from rfl,Derivation.extendOfIsLocalization_algebraMap]
    change algebraMap A L (d.liftQuotient I stable (Ideal.Quotient.mk I P)) = _
    rw [Derivation.liftQuotient_mk]
    rfl

end DimensionGrowth
