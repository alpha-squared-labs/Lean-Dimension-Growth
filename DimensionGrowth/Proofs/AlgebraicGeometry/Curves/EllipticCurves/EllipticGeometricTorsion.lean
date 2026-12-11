/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticHalvingPoints
public import Mathlib.FieldTheory.IsSepClosed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.NatCard

/-! Multiplication by two on the geometric fibres. The nonidentity
two-torsion points are the roots of the cubic. Each further doubling
fibre has four distinct points, even over the separable closure of an
imperfect function field. -/

public noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open DimensionGrowth.EllipticQuadraticPointCount (curve rhs)
open scoped Classical
namespace DimensionGrowth.EllipticHalving

variable {k : Type} [Field k] [DecidableEq k] [NeZero (2:k)] (a b c : k)

@[expose] def rootPoint [(curve a b c).IsElliptic] (x : k) (root : (cubic a b c).eval x = 0) :
    (curve a b c).toAffine.Point := Point.mk (x := x) (y := 0) <| by
  have eq := cubic_map_eval (RingHom.id k) a b c x
  simp only [eval₂_id, RingHom.id_apply] at eq
  simpa only [equation_iff, curve, rhs, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0)] using
    (eq.symm.trans root).symm

/-- The initial degree-three cover gives precisely the nonzero points
killed by two over the given field. -/
@[expose] def rootsEquivNonzeroTwo [(curve a b c).IsElliptic] :
    {x : k // (cubic a b c).eval x = 0} ≃
      {Q : (curve a b c).toAffine.Point // (2:ℕ) • Q = 0 ∧ Q ≠ 0} := by
  let f (x : {x : k // (cubic a b c).eval x = 0}) :
      {Q : (curve a b c).toAffine.Point // (2:ℕ) • Q = 0 ∧ Q ≠ 0} :=
    ⟨rootPoint a b c x.val x.property, by
      refine ⟨?_, Point.some_ne_zero _⟩
      rw [two_nsmul]
      apply Point.add_self_of_Y_eq
      simp [negY, curve]⟩
  apply Equiv.ofBijective f
  constructor
  · intro u v eq
    exact Subtype.ext (Point.some.inj (congrArg Subtype.val eq)).1
  · rintro ⟨Q,dbl,nz⟩
    cases Q with
    | zero => exact (nz rfl).elim
    | some x y h =>
      have ny : y=0 := by
        by_contra ne
        have nv : y ≠ (curve a b c).toAffine.negY x y := by
          intro eq
          change y = -y-0*x-0 at eq
          exact ne ((mul_eq_zero.mp (show 2*y=0 by linear_combination eq)).resolve_left (NeZero.ne _))
        rw [two_nsmul, Point.add_self_of_Y_ne nv] at dbl
        exact Point.some_ne_zero _ dbl
      subst y
      have eq := (equation_iff ..).mp h.1
      have z : (cubic a b c).eval x = 0 := by
        rw [← eval₂_id, cubic_map_eval]
        simpa [curve, rhs] using eq.symm
      exact ⟨⟨x,z⟩,rfl⟩

private theorem rootCount [IsSepClosed k] (P : k[X]) (monic : P.Monic) (sep : P.Separable) :
    Nat.card {u : k // P.eval u = 0} = P.natDegree := by
  let e : {u : k // P.eval u = 0} ≃ P.roots.toFinset :=
    Equiv.subtypeEquivRight fun x ↦ by simp [mem_roots monic.ne_zero, IsRoot.def]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Multiset.toFinset_card_of_nodup (nodup_roots sep)]
  exact (IsSepClosed.splits_of_separable _ sep).natDegree_eq_card_roots.symm

variable [IsSepClosed k] [(curve a b c).IsElliptic]

/-- Every geometric doubling fibre, including the identity fibre. -/
theorem doubling_fibre_card (P : (curve a b c).toAffine.Point) :
    Nat.card {Q : (curve a b c).toAffine.Point // (2:ℕ) • Q = P} = 4 := by
  cases P with
  | zero =>
    let K := {Q : (curve a b c).toAffine.Point // (2:ℕ) • Q = 0}
    let O : K := ⟨0, nsmul_zero ..⟩
    let e : {Q : K // Q ≠ O} ≃ {Q : (curve a b c).toAffine.Point // (2:ℕ) • Q = 0 ∧ Q ≠ 0} :=
      { toFun := fun Q ↦ ⟨Q.val.val, Q.val.property, fun h ↦ Q.property (Subtype.ext h)⟩
        invFun := fun Q ↦ ⟨⟨Q.val,Q.property.1⟩, fun h ↦ Q.property.2 (congrArg Subtype.val h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    obtain ⟨mo,deg⟩ := cubic_degree a b c
    have sep := mo.etale_adjoinRoot_iff.mp (cubic_finiteEtale a b c inferInstance).1
    have card : Nat.card {Q : K // Q ≠ O} = 3 := by
      rw [Nat.card_congr (e.trans (rootsEquivNonzeroTwo a b c).symm), rootCount _ mo sep, deg]
    have : Finite {Q : K // Q ≠ O} := Nat.finite_of_card_ne_zero (card ▸ (by decide : 3 ≠ 0))
    change Nat.card K = 4
    rw [← Nat.card_congr (Equiv.optionSubtypeNe O), Finite.card_option, card]
  | some s v h =>
    obtain ⟨mo,deg⟩ := tangent_degree a b s v
    have eq : v^2 = rhs a b c s := by simpa [curve, rhs] using (equation_iff ..).mp h.1
    have sep := mo.etale_adjoinRoot_iff.mp
      (tangent_finiteEtale a b c s v (2:k)⁻¹ (mul_inv_cancel₀ (NeZero.ne _)) inferInstance eq).1
    rw [Nat.card_congr (halvesEquivRoots h), rootCount _ mo sep, deg]

/-- The full geometric two-power torsion, defined using the addition
law of the actual elliptic curve. -/
theorem twoPower_card (n : ℕ) :
    Nat.card {Q : (curve a b c).toAffine.Point // (2^n : ℕ) • Q = 0} = 4^n := by
  let A := (curve a b c).toAffine.Point
  let T (j : ℕ) := {Q : A // (2^j:ℕ) • Q = 0}
  change Nat.card (T n) = 4^n
  induction n with
  | zero =>
    let e : T 0 ≃ PUnit.{1} :=
      { toFun := fun _ ↦ .unit, invFun := fun _ ↦ ⟨0, nsmul_zero ..⟩
        left_inv := fun x ↦ Subtype.ext (by simpa using x.property.symm)
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    simp
  | succ n ih =>
    have : Finite (T n) := Nat.finite_of_card_ne_zero (ih.trans_ne (by positivity))
    letI := Fintype.ofFinite (T n)
    let e : T (n+1) ≃ Σ P : T n, {Q : A // (2:ℕ) • Q = P.val} :=
      { toFun := fun Q ↦ ⟨⟨2 • Q.val, by rw [← mul_nsmul, ← pow_succ']; exact Q.property⟩, ⟨Q.val,rfl⟩⟩
        invFun := fun P ↦ ⟨P.2.val, by rw [pow_succ', mul_nsmul, P.2.property]; exact P.1.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := by
          rintro ⟨⟨P,tors⟩,⟨Q,eq⟩⟩
          change 2 • Q = P at eq
          subst P
          rfl }
    have fibres (P : T n) : Nat.card {Q : A // (2:ℕ) • Q = P.val} = 4 :=
      doubling_fibre_card a b c P.val
    have (P : T n) : Finite {Q : A // (2:ℕ) • Q = P.val} :=
      Nat.finite_of_card_ne_zero ((fibres P).trans_ne (by decide))
    rw [Nat.card_congr e, Nat.card_sigma]
    simp only [fibres, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, ih, pow_succ, Nat.cast_id]

end DimensionGrowth.EllipticHalving
