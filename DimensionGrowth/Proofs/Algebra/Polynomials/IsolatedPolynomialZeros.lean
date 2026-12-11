/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! Finiteness of the points of an affine algebraic set with zero tangent
space. A divided difference matrix, invertible at the point, shows that its
evaluation ideal is a minimal prime. This works over an arbitrary field. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Polynomial divided differences specializing on the diagonal to the
first partial derivatives, with no division in the coefficient field. -/
theorem polynomialDifference_rows (w : Vec k n) (f : Poly k n) :
    ∃ D : Fin n → Poly k n,
      f - C (eval w f) = ∑ i, D i * (X i - C (w i)) ∧
      ∀ i, eval w (D i) = eval w (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0,by simp,by simp⟩
  | add f g hf hg =>
    obtain ⟨D,fd,dd⟩ := hf
    obtain ⟨E,ge,de⟩ := hg
    refine ⟨D+E,?_,fun i ↦ by simp [dd,de]⟩
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,← fd,← ge,map_add]
    ring
  | mul_X f j hf =>
    obtain ⟨D,fd,dd⟩ := hf
    let E (i : Fin n) := D i * X j + if i = j then C (eval w f) else 0
    refine ⟨E,?_,?_⟩
    · simp only [E,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
        ite_true,map_mul,eval_X]
      rw [show (∑ i, D i * X j * (X i - C (w i))) =
        (∑ i, D i * (X i - C (w i))) * X j by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring,← fd]
      ring
    · intro i
      by_cases h : i = j
      · subst j; simp [E,dd,pderiv_X,add_comm,mul_comm]
      · simp [E,h,Ne.symm h,dd,pderiv_X,mul_comm]

private theorem evaluationIdeal_minimal (I : Ideal (Poly k n)) (w : Vec k n)
    (inside : I ≤ vanishingIdeal k {w})
    (rows : ∀ i : Fin n, ∃ f ∈ I, gradientAt f w = Pi.single i 1) :
    vanishingIdeal k {w} ∈ I.minimalPrimes := by
  classical
  let M := vanishingIdeal k {w}
  obtain ⟨P,hP,below⟩ := Ideal.exists_minimalPrimes_le (J := M) inside
  let _ := hP.isPrime
  let π := Ideal.Quotient.mk P
  choose f mem jac using rows
  choose D diff grad using fun i ↦ polynomialDifference_rows w (f i)
  let A := Matrix.of D
  have at_w : A.map (eval w) = 1 := by
    ext i j
    change eval w (D i j) = _
    rw [grad]
    change gradientAt (f i) w j = _
    rw [jac]
    simp [Pi.single_apply,Matrix.one_apply,eq_comm]
  have nd : (A.map π).det ≠ 0 := by
    change (π.mapMatrix A).det ≠ 0
    rw [← RingHom.map_det]
    intro hz
    have inP := (Ideal.Quotient.eq_zero_iff_mem).mp hz
    have ev : eval w A.det = 0 := (mem_vanishingIdeal_singleton_iff _ _).mp (below inP)
    rw [RingHom.map_det] at ev
    change (A.map (eval w)).det = 0 at ev
    rw [at_w,Matrix.det_one] at ev
    exact one_ne_zero ev
  let diffX (i : Fin n) : Poly k n := X i - C (w i)
  have zero : A.map π *ᵥ (π ∘ diffX) = 0 := by
    ext i
    rw [← RingHom.map_mulVec]
    have eq : (A *ᵥ diffX) i = f i := by
      have ev : eval w (f i) = 0 := (mem_vanishingIdeal_singleton_iff _ _).mp (inside (mem i))
      change (∑ j, D i j * (X j - C (w j))) = f i
      simpa only [ev,map_zero,sub_zero] using (diff i).symm
    exact eq ▸ Ideal.Quotient.eq_zero_iff_mem.mpr (hP.le (mem i))
  have same := Matrix.eq_zero_of_mulVec_eq_zero nd zero
  have eq : M = P := le_antisymm (fun g hg ↦ by
    have ev : eval w g = 0 := (mem_vanishingIdeal_singleton_iff _ _).mp hg
    obtain ⟨row,expansion,_⟩ := polynomialDifference_rows w g
    rw [ev,map_zero,sub_zero] at expansion
    rw [expansion]
    exact P.sum_mem fun j _ ↦ P.mul_mem_left _ (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun same j))) below
  change M ∈ I.minimalPrimes
  rw [eq]; exact hP

private def gradientMap (x : Vec k n) : Poly k n →ₗ[k] Vec k n where
  toFun f := gradientAt f x
  map_add' f g := funext fun i ↦ by simp [gradientAt]
  map_smul' c f := funext fun i ↦ by simp [gradientAt,smul_eq_C_mul]

/-- The rational points where every tangent vector annihilated by the
differentials of the defining ideal is zero form a finite set. -/
theorem finite_of_trivial_tangent (S T : Set (Vec k n)) (sub : T ⊆ S)
    (trivial : ∀ x ∈ T, ∀ v : Vec k n, (∀ f ∈ vanishingIdeal k S, dot (gradientAt f x) v = 0) → v = 0) :
    T.Finite := by
  classical
  let I := vanishingIdeal k S
  let pt (x : Vec k n) := vanishingIdeal k {x}
  apply I.finite_minimalPrimes_of_isNoetherianRing.of_injOn (f := pt)
  · intro x hx
    apply evaluationIdeal_minimal I x (vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr (sub hx)))
    let V := Submodule.map (gradientMap x) (I.restrictScalars k)
    have full : V = ⊤ := by
      by_contra notfull
      obtain ⟨g,hg,ker⟩ := V.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr notfull)
      obtain ⟨v,rfl⟩ := (dotProductEquiv k (Fin n)).surjective g
      have eq : v = 0 := trivial x hx v (fun f hf ↦
        (dotProduct_comm (gradientAt f x) v).trans
          (show dotProduct v (gradientAt f x) = 0 from ker (show gradientAt f x ∈ V from ⟨f,hf,rfl⟩)))
      exact hg (eq ▸ map_zero _)
    intro i
    have mem : Pi.single i (1:k) ∈ V := full ▸ Submodule.mem_top
    exact mem
  · intro x _ z _ eq
    ext j
    have inX : X j - C (x j) ∈ pt x := (mem_vanishingIdeal_singleton_iff _ _).mpr (by simp)
    have ev := (mem_vanishingIdeal_singleton_iff _ _).mp (eq ▸ inX)
    simpa using (sub_eq_zero.mp (show z j - x j = 0 by simpa using ev)).symm

end DimensionGrowth
