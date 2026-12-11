/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Divisors.CurveUnramifiedInterpolationFibres
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-! Every prime over a scalar parameter gives an actual rational point
on the finite chart. Its lift to an open obtained by deleting parameter
fibres exists whenever the scalar avoids its denominator. -/

@[expose] public noncomputable section
open Polynomial DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.CurveInterpolation

variable {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
  [Algebra k[X] A] [IsScalarTower k k[X] A] [Module.Finite k[X] A]

theorem rationalEvaluationOfMaximal (q : Ideal A) [q.IsMaximal] :
    ∃ x : A →ₐ[k] k, RingHom.ker x = q := by
  have : Algebra.FiniteType k A := .trans (inferInstance : Algebra.FiniteType k k[X]) inferInstance
  let := Ideal.Quotient.field q
  have : Module.Finite k (A ⧸ q) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ q)
  let t : k ≃ₐ[k] (A ⧸ q) := AlgEquiv.ofBijective (Algebra.ofId k _)
    (IsAlgClosed.ringHom_bijective_of_isIntegral (algebraMap k (A ⧸ q)) (Algebra.isIntegral_def.mp inferInstance))
  let x := t.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k q)
  refine ⟨x,?_⟩
  ext a
  change t.symm (Ideal.Quotient.mk q a) = 0 ↔ a ∈ q
  rw [map_eq_zero_iff _ t.symm.injective,Ideal.Quotient.eq_zero_iff_mem]

/-- Each branch of a full scalar fibre has an evaluation with exactly
that kernel. -/
def parameterFibrePoint {c : k} (q : (rationalParameterIdeal c).primesOver A) : A →ₐ[k] k :=
  letI : q.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q.val (rationalParameterIdeal c)
  (rationalEvaluationOfMaximal (k := k) q.val).choose

lemma parameterFibrePoint_ker {c : k} (q : (rationalParameterIdeal c).primesOver A) :
    RingHom.ker (parameterFibrePoint q) = q.val := by
  let : q.val.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q.val (rationalParameterIdeal c)
  exact (rationalEvaluationOfMaximal (k := k) q.val).choose_spec

/-- The parameter value at a branch of its scalar fibre is the chosen scalar. -/
theorem parameterFibrePoint_parameter {c : k} (q : (rationalParameterIdeal c).primesOver A) :
    parameterFibrePoint q (algebraMap k[X] A X) = c := by
  let x := parameterFibrePoint q
  have mem : algebraMap k[X] A (X - C c) ∈ q.val := by
    change X - C c ∈ q.val.under k[X]
    rw [← q.val.over_def (rationalParameterIdeal c)]
    exact Ideal.subset_span rfl
  rw [← parameterFibrePoint_ker q] at mem
  change x (algebraMap k[X] A (X - C c)) = 0 at mem
  rw [map_sub,map_sub] at mem
  change x (algebraMap k[X] A X) - x (algebraMap k[X] A (algebraMap k k[X] c)) = 0 at mem
  rw [← IsScalarTower.algebraMap_apply,x.commutes] at mem
  exact sub_eq_zero.mp mem

/-- Evaluating a base polynomial at a marked branch is ordinary scalar
substitution. -/
theorem parameterFibrePoint_polynomial {c : k} (q : (rationalParameterIdeal c).primesOver A) (p : k[X]) :
    parameterFibrePoint q (algebraMap k[X] A p) = eval c p := by
  let x := parameterFibrePoint q
  have eq : x.toRingHom.comp (algebraMap k[X] A) = evalRingHom c := by
    apply Polynomial.ringHom_ext
    · intro a
      change x (algebraMap k[X] A (algebraMap k k[X] a)) = eval c (C a)
      rw [← IsScalarTower.algebraMap_apply,x.commutes,eval_C]; rfl
    · change x (algebraMap k[X] A X) = eval c X
      rw [eval_X]
      exact parameterFibrePoint_parameter q
  exact RingHom.congr_fun eq p

/-- When the scalar avoids the roots of the base denominator, the actual
branch point lifts to the localized étale chart. Its restriction recovers
the original evaluation on every regular function. -/
theorem exists_parameterFibrePoint_lift {c : k} (q : (rationalParameterIdeal c).primesOver A)
    (f : k[X]) (nonzero : eval c f ≠ 0) :
    ∃ x : Localization.Away (algebraMap k[X] A f) →ₐ[k] k,
      ∀ a, x (algebraMap A _ a) = parameterFibrePoint q a := by
  let z := parameterFibrePoint q
  let h := algebraMap k[X] A f
  have nh : IsUnit (z h) := isUnit_iff_ne_zero.mpr ((parameterFibrePoint_polynomial q f).symm ▸ nonzero)
  let θ : Localization.Away h →+* k := IsLocalization.Away.lift h (g := z.toRingHom) nh
  have restrict (a : A) : θ (algebraMap A _ a) = z a := IsLocalization.Away.lift_eq _ _ _
  refine ⟨{ θ with commutes' := fun a ↦ ?_ },restrict⟩
  change θ (algebraMap k (Localization.Away h) a) = algebraMap k k a
  exact (congrArg θ (IsScalarTower.algebraMap_apply k A (Localization.Away h) a)).trans
    ((restrict _).trans (z.commutes a))

/-- All branches of all fibres indexed by a finite set of scalars. -/
abbrev fullFibreMarks (A : Type) [CommRing A] [Algebra k[X] A] (s : Finset k) :=
  (a : s) × (rationalParameterIdeal (a : k)).primesOver A

/-- The whole collection of marks remembers the distinguished branch,
every branch over the chosen double fibres, and the other branches over
the simple fibre. -/
def allParameterFibreMark (s : Finset k) {c : k} (o : (rationalParameterIdeal c).primesOver A) :
    Option (fullFibreMarks A s) ⊕ {q : (rationalParameterIdeal c).primesOver A // q ≠ o} →
      (a : k) × (rationalParameterIdeal a).primesOver A :=
  Sum.elim (Option.elim' ⟨c,o⟩ (fun q ↦ ⟨q.1.val,q.2⟩)) (fun q ↦ ⟨c,q.val⟩)

omit [IsAlgClosed k] [Algebra k A] [IsScalarTower k k[X] A] [Module.Finite k[X] A] in
theorem allParameterFibreMark_injective (s : Finset k) {c : k} (apart : c ∉ s)
    (o : (rationalParameterIdeal c).primesOver A) : Function.Injective (allParameterFibreMark s o) := by
  rintro (x|x) (y|y) h
  · cases x with
    | none =>
      cases y with
      | none => rfl
      | some y =>
        have eq : c = y.1.val := congrArg Sigma.fst h
        exact (apart (eq ▸ y.1.property)).elim
    | some x =>
      cases y with
      | none =>
        have eq : x.1.val = c := congrArg Sigma.fst h
        exact (apart (eq ▸ x.1.property)).elim
      | some y =>
        rcases x with ⟨⟨a,ha⟩,p⟩
        rcases y with ⟨⟨b,hb⟩,q⟩
        change (Sigma.mk a p : (u : k) × (rationalParameterIdeal u).primesOver A) = Sigma.mk b q at h
        cases h
        rfl
  · cases x with
    | none =>
      have eq : o = y.val := Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq
      exact (y.property eq.symm).elim
    | some x =>
      have eq : x.1.val = c := congrArg Sigma.fst h
      exact (apart (eq ▸ x.1.property)).elim
  · cases y with
    | none =>
      have eq : x.val = o := Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq
      exact (x.property eq).elim
    | some y =>
      have eq : c = y.1.val := congrArg Sigma.fst h
      exact (apart (eq ▸ y.1.property)).elim
  · congr 1
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

/-- The evaluators of all branches over all scalars are distinct, even
when the covering has more than one point in a fibre. -/
theorem parameterFibrePoint_injective :
    Function.Injective (fun q : (a : k) × (rationalParameterIdeal a).primesOver A ↦ parameterFibrePoint q.2) := by
  rintro ⟨a,p⟩ ⟨b,q⟩ h
  have e : a = b := by
    simpa only [parameterFibrePoint_parameter] using DFunLike.congr_fun h (algebraMap k[X] A X)
  subst b
  have eq : p.val = q.val := (parameterFibrePoint_ker p).symm.trans
    ((congrArg (fun z : A →ₐ[k] k ↦ RingHom.ker z) h).trans (parameterFibrePoint_ker q))
  exact congrArg (Sigma.mk a) (Subtype.ext eq)

end DimensionGrowth.CurveInterpolation
