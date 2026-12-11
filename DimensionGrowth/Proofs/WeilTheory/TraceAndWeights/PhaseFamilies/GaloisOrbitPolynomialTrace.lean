/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.TraceSeparatedPolynomialWeil
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Gather distinct conjugate coordinates into a polynomial of the same top
degree inside the field trace. This also works when the characteristic divides
the orbit length and the conjugate summands have unrelated coefficients. -/
@[expose] public noncomputable section
open Polynomial
open scoped Classical
namespace DimensionGrowth
variable {k E I : Type} [Field k] [Field E] [Algebra k E] [Fintype k] [Fintype E] [Fintype I]

private theorem traceOne_outside_kernel (L : E →ₗ[k] E) (nz : L ≠ 0) :
    ∃ c : E, Algebra.trace k E c = 1 ∧ L c ≠ 0 := by
  obtain ⟨u,hu⟩ := Algebra.trace_surjective k E 1
  by_contra! all
  apply nz
  ext x
  have trace : Algebra.trace k E (x+(1-Algebra.trace k E x) • u) = 1 := by
    rw [map_add,map_smul,hu,smul_eq_mul,mul_one]
    ring
  simpa only [map_add,map_smul,all u hu,smul_zero,add_zero,LinearMap.zero_apply] using
    all _ trace

/-- A nonzero top coefficient in one summand suffices to preserve the
degree of the descended trace polynomial. -/
theorem galoisOrbitPolynomial_trace (g : I → (E ≃ₐ[k] E)) (distinct : Function.Injective g)
    (P : I → E[X]) (D : ℕ) (degrees : ∀ i, (P i).natDegree ≤ D)
    (top : ∃ i, (P i).coeff D ≠ 0) : ∃ H : E[X], H.natDegree = D ∧ ∀ (y : E) (a : k),
      algebraMap k E a = ∑ i, (P i).eval (g i y) → Algebra.trace k E (H.eval y) = a := by
  let A (i : I) := (g i).symm ((P i).coeff D)
  let L : E →ₗ[k] E := ∑ i, A i • (g i).symm.toLinearMap
  let φ (i : I) : E →ₐ[k] E := (g i).symm.toAlgHom
  have inj : Function.Injective φ := fun i j hij ↦ distinct (AlgEquiv.symm_bijective.injective (AlgEquiv.coe_toAlgHom_injective hij))
  have ind : LinearIndependent E (fun i ↦ (g i).symm.toLinearMap) :=
    (linearIndependent_algHom_toLinearMap k E E).comp φ inj
  have nz : L ≠ 0 := by
    intro z
    obtain ⟨i,hi⟩ := top
    exact hi ((g i).symm.injective ((Fintype.linearIndependent_iff.mp ind A z i).trans ((g i).symm.map_zero).symm))
  obtain ⟨c,hc,nonzero⟩ := traceOne_outside_kernel L nz
  let H := ∑ i, (C c * P i).map (g i).symm.toRingHom
  refine ⟨H,natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_,?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      natDegree_map_le.trans ((natDegree_C_mul_le ..).trans (degrees i))
  · dsimp only [H]
    rw [finsetSum_coeff]
    have app (i : I) (x : E) : (g i).symm.toRingHom x = (g i).symm x := rfl
    simp only [coeff_map,coeff_C_mul,map_mul,app]
    simpa only [L,A,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,AlgEquiv.toLinearMap_apply,mul_comm] using nonzero
  · intro y a ha
    have value (i : I) : ((C c * P i).map (g i).symm.toRingHom).eval y =
        (g i).symm (c*(P i).eval (g i y)) := by
      have v := eval_map_apply (g i).symm.toRingHom (p := C c * P i) (g i y)
      change _ = (g i).symm _ at v
      rw [show (g i).symm.toRingHom (g i y) = y from (g i).symm_apply_apply _,eval_mul,eval_C] at v
      exact v
    have evalSum : H.eval y = ∑ i, (g i).symm (c*(P i).eval (g i y)) := by
      change evalRingHom y H = _
      rw [show H = _ from rfl,map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ value i
    rw [evalSum,map_sum]
    simp_rw [Algebra.trace_eq_of_algEquiv]
    rw [←map_sum,←Finset.mul_sum,←ha,mul_comm,←Algebra.smul_def,map_smul,hc,smul_eq_mul,mul_one]

/-- A Cartesian product of Frobenius orbits supplies an actual trace-separated
presentation over the original finite field. The constant is taken in k. -/
theorem traceSeparatedPhase_of_galoisOrbits {m h : ℕ} (F : Poly k m) (E' : Fin h → Type)
    [∀ i, Field (E' i)] [∀ i, Fintype (E' i)] [∀ i, Algebra k (E' i)]
    (coord : Vec k m ≃ᵃ[k] ((i : Fin h) → E' i)) (w : k) (value : (i : Fin h) → E' i → k)
    (split : ∀ x, MvPolynomial.eval x F = w + ∑ i, value i (coord x i))
    (J : Fin h → Type) [∀ i, Fintype (J i)]
    (g : (i : Fin h) → J i → (E' i ≃ₐ[k] E' i)) (distinct : ∀ i, Function.Injective (g i))
    (P : (i : Fin h) → J i → Polynomial (E' i))
    (degrees : ∀ i j, (P i j).natDegree ≤ F.totalDegree) (top : ∀ i, ∃ j, (P i j).coeff F.totalDegree ≠ 0)
    (orbit : ∀ i y, algebraMap k (E' i) (value i y) = ∑ j, (P i j).eval (g i j y)) :
    Nonempty (TraceSeparatedPhase F h) := by
  choose H deg tr using fun i ↦ galoisOrbitPolynomial_trace (g i) (distinct i) (P i) F.totalDegree (degrees i) (top i)
  exact ⟨{ field := E'
           coordinates := coord
           polynomial := H
           degree := deg
           constant := w
           values := fun x ↦ (split x).trans (congrArg (w+·) (Finset.sum_congr rfl fun i _ ↦ (tr i _ _ (orbit i _)).symm)) }⟩

end DimensionGrowth
