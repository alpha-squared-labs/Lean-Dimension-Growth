/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.CurveLinearSections
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionBirational
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.DescentHeight
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Bounded integer centres for projection of a space curve in the strong coefficient-height cutoff.
On the chart where the third linear form is nonzero, each grid row
pulls back to a hyperplane. A row containing the whole curve accounts
for the entire image. Every proper row contains at most the degree
many image points. The estimate also works in positive characteristic
when the grid entries are distinct in the field. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

/-- Integer pairs in the image of three linear forms on an integral curve.
The forms may have common zeros on the curve. -/
theorem curveProjection_gridExceptions {k : Type*} [Field k] {n e : ℕ}
    (I : Ideal (Poly k n)) (hi : IsProjectiveIdeal I) (degree : DimDegree I 1 e) (pos : 0 < e)
    (L : Fin 3 → Poly k n) (hom : ∀ i, (L i).IsHomogeneous 1)
    (T : Finset ℤ) (distinct : Set.InjOn (fun i : ℤ ↦ (i:k)) T) :
    ∃ bad : Finset (ℤ × ℤ), bad.card ≤ e*T.card ∧ ∀ u ∈ T ×ˢ T, u ∉ bad →
      ∀ z ∈ zeroLocus k I, eval z (L 2) ≠ 0 →
        ¬ (eval z (L 0) = (u.1:k)*eval z (L 2) ∧ eval z (L 1) = (u.2:k)*eval z (L 2)) := by
  let hits (u : ℤ × ℤ) (q : Point k n) := eval q.rep (L 2) ≠ 0 ∧
    eval q.rep (L 0) = (u.1:k)*eval q.rep (L 2) ∧ eval q.rep (L 1) = (u.2:k)*eval q.rep (L 2)
  let bad := (T ×ˢ T).filter fun u ↦ ∃ q ∈ idealPoints I, hits u q
  have grid (u) (hu : u ∈ bad) := Finset.mem_product.mp (Finset.mem_filter.mp hu).1
  have witness (u) (hu : u ∈ bad) := (Finset.mem_filter.mp hu).2
  let row (j : ℤ) := L 1 - C (j:k)*L 2
  have value (z : Vec k n) (j : ℤ) : eval z (row j) = eval z (L 1) - (j:k)*eval z (L 2) := by simp [row]
  have bound : bad.card ≤ e*T.card := by
    by_cases whole : ∃ j ∈ T, row j ∈ I
    · obtain ⟨j,hj,mem⟩ := whole
      have sub : bad ⊆ T ×ˢ {j} := by
        intro u hu
        obtain ⟨q,on,hz,_,second⟩ := witness u hu
        have eq : eval q.rep (row j) = 0 := on _ mem
        rw [value,sub_eq_zero,second] at eq
        exact Finset.mem_product.mpr ⟨(grid u hu).1,Finset.mem_singleton.mpr
          (distinct (grid u hu).2 hj (mul_right_cancel₀ hz eq))⟩
      exact (Finset.card_le_card sub).trans (by simpa using Nat.le_mul_of_pos_left T.card pos)
    · let fibre (j : ℤ) := bad.filter (fun u ↦ u.2 = j)
      have count (j) (hj : j ∈ T) : (fibre j).card ≤ e := by
        obtain ⟨finite,cap⟩ := curve_proper_linear_cut I hi degree (row j)
          ((hom 1).sub ((hom 2).C_mul _)) (fun h ↦ whole ⟨j,hj,h⟩)
        choose q on hit using fun u : fibre j ↦ witness u.val (Finset.mem_filter.mp u.property).1
        let lift (u : fibre j) : ↥finite.toFinset := ⟨q u,finite.mem_toFinset.mpr
          ⟨on u,show eval (q u).rep (row j) = 0 by
            rw [value,← (Finset.mem_filter.mp u.property).2,(hit u).2.2,sub_self]⟩⟩
        have inj : Function.Injective lift := by
          intro u v h
          have eq : q u = q v := congrArg Subtype.val h
          have same := (hit u).2.1
          rw [eq,(hit v).2.1] at same
          apply Subtype.ext
          exact Prod.ext (distinct (grid _ (Finset.mem_filter.mp u.property).1).1
            (grid _ (Finset.mem_filter.mp v.property).1).1 (mul_right_cancel₀ (hit v).1 same.symm))
            ((Finset.mem_filter.mp u.property).2.trans (Finset.mem_filter.mp v.property).2.symm)
        exact (Finset.card_le_card_of_injective inj).trans ((Set.ncard_eq_toFinset_card _ finite).symm ▸ cap)
      calc
        _ = ∑ j ∈ T, (fibre j).card := Finset.card_eq_sum_card_fiberwise fun u hu ↦ (grid u hu).2
        _ ≤ ∑ _j ∈ T, e := Finset.sum_le_sum count
        _ = _ := by simp [Nat.mul_comm]
  refine ⟨bad,bound,fun u hu keep z hz nz ratios ↦ ?_⟩
  have nzv : z ≠ 0 := fun he ↦ nz (he ▸ (by simpa using (hom 2).eval_smul (0:k) z))
  let q := Projectivization.mk k z nzv
  obtain ⟨a,scale⟩ := Projectivization.exists_smul_eq_mk_rep k z nzv
  have rep : q.rep = (a:k) • z := scale.symm
  have val (i) : eval q.rep (L i) = (a:k)*eval z (L i) := by rw [rep,(hom i).eval_smul,pow_one]
  apply keep
  refine Finset.mem_filter.mpr ⟨hu,q,show q.rep ∈ zeroLocus k I by
    rw [rep]; exact homogeneous_zeroLocus_smul I hi.1 hz _,?_,?_,?_⟩
  · rw [val]; exact mul_ne_zero a.ne_zero nz
  · rw [val,val,ratios.1,mul_left_comm]
  · rw [val,val,ratios.2,mul_left_comm]

/-- The projection preserving the affine chart, with centre [0:i:j:1]. -/
def boundaryCentreMatrix (u : ℤ × ℤ) : Matrix (Fin 3) (Fin 4) ℤ :=
  !![1,0,0,0; 0,1,0,-u.1; 0,0,1,-u.2]

theorem boundaryCentreMatrix_apply {k : Type*} [Field k] (u : ℤ × ℤ) (z : Vec k 4) :
    intMap (boundaryCentreMatrix u) z = ![z 0,z 1-(u.1:k)*z 3,z 2-(u.2:k)*z 3] := by
  funext i
  fin_cases i <;> simp [intMap,boundaryCentreMatrix,Fin.sum_univ_four,sub_eq_add_neg]

/-- Choose which of the four coordinates defines the affine chart. -/
def chartCentreMatrix (σ : Equiv.Perm (Fin 4)) (u : ℤ × ℤ) : Matrix (Fin 3) (Fin 4) ℤ :=
  fun i j ↦ boundaryCentreMatrix u i (σ.symm j)

theorem chartCentreMatrix_apply {k : Type*} [Field k] (σ : Equiv.Perm (Fin 4))
    (u : ℤ × ℤ) (z : Vec k 4) :
    intMap (chartCentreMatrix σ u) z = intMap (boundaryCentreMatrix u) (z ∘ σ) := by
  funext i
  simpa [intMap,chartCentreMatrix] using
    (Equiv.sum_comp σ (fun j ↦ (boundaryCentreMatrix u i (σ.symm j):k)*z j)).symm

/-- For a fixed affine point of the cone, outside at most e times
the grid side the centre misses the curve and the vector fibre over
the chosen image is a singleton. This applies to a geometric generic point. -/
theorem spaceCurve_projectionExceptions {k : Type*} [Field k] {e : ℕ}
    (I : Ideal (Poly k 4)) (hi : IsProjectiveIdeal I) (degree : DimDegree I 1 e) (pos : 0 < e)
    (σ : Equiv.Perm (Fin 4)) (x : Vec k 4) (affine : x (σ 0) ≠ 0) (T : Finset ℤ)
    (distinct : Set.InjOn (fun i : ℤ ↦ (i:k)) T) :
    ∃ bad : Finset (ℤ × ℤ), bad.card ≤ e*T.card ∧ ∀ u ∈ T ×ˢ T, u ∉ bad →
      (∀ z ∈ zeroLocus k I, intMap (chartCentreMatrix σ u) z = 0 → z = 0) ∧
      ∀ z ∈ zeroLocus k I, intMap (chartCentreMatrix σ u) z = intMap (chartCentreMatrix σ u) x → z = x := by
  let L (i : Fin 3) : Poly k 4 := C (x (σ 0))*X (σ i.succ) - C (x (σ i.succ))*X (σ 0)
  have val (z : Vec k 4) (i : Fin 3) :
      eval z (L i) = x (σ 0)*z (σ i.succ)-x (σ i.succ)*z (σ 0) := by simp [L]
  obtain ⟨bad,bound,avoid⟩ := curveProjection_gridExceptions I hi degree pos L
    (fun i ↦ ((isHomogeneous_X k _).C_mul _).sub ((isHomogeneous_X k _).C_mul _)) T distinct
  refine ⟨bad,bound,fun u hu keep ↦ ?_⟩
  have direction (z : Vec k 4) (hz : z ∈ zeroLocus k I)
      (h₁ : eval z (L 0) = (u.1:k)*eval z (L 2)) (h₂ : eval z (L 1) = (u.2:k)*eval z (L 2)) :
      eval z (L 2) = 0 := by by_contra h; exact avoid u hu keep z hz h ⟨h₁,h₂⟩
  constructor
  · intro z hz h
    rw [chartCentreMatrix_apply,boundaryCentreMatrix_apply] at h
    have z0 : z (σ 0) = 0 := congrFun h 0
    have z1 : z (σ 1) - (u.1:k)*z (σ 3) = 0 := congrFun h 1
    have z2 : z (σ 2) - (u.2:k)*z (σ 3) = 0 := congrFun h 2
    have van := direction z hz (by simp [val,z0,sub_eq_zero.mp z1]; ring)
      (by simp [val,z0,sub_eq_zero.mp z2]; ring)
    have z3 : z (σ 3) = 0 := by simpa [val,z0,affine] using van
    funext i
    obtain ⟨i,rfl⟩ := σ.surjective i
    fin_cases i <;> simp_all
  · intro z hz h
    simp only [chartCentreMatrix_apply,boundaryCentreMatrix_apply] at h
    have z0 : z (σ 0) = x (σ 0) := congrFun h 0
    have z1 : z (σ 1) - (u.1:k)*z (σ 3) = x (σ 1) - (u.1:k)*x (σ 3) := congrFun h 1
    have z2 : z (σ 2) - (u.2:k)*z (σ 3) = x (σ 2) - (u.2:k)*x (σ 3) := congrFun h 2
    have van := direction z hz (by simp [val,z0]; linear_combination x (σ 0)*z1)
      (by simp [val,z0]; linear_combination x (σ 0)*z2)
    rw [val,z0,sub_eq_zero] at van
    have z3 : z (σ 3) = x (σ 3) := mul_left_cancel₀ affine (van.trans (mul_comm _ _))
    rw [z3] at z1 z2
    funext i
    obtain ⟨i,rfl⟩ := σ.surjective i
    fin_cases i
    · exact z0
    · exact sub_left_inj.mp z1
    · exact sub_left_inj.mp z2
    · exact z3

end DimensionGrowth
