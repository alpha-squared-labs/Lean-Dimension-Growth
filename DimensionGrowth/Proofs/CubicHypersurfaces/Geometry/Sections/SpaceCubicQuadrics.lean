/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.SpaceCurveProjection
public import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Seven distinct points on an integral cubic determine its quadratic
relations by Bézout. For a plane projection with cubic image, they give
two relations linear in the omitted coordinate, with independent linear
coefficients on the plane. All equations are over the ground field. -/

public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth

variable {K : Type} [Field K]

theorem sevenPoints_force_quadric (I : Ideal (Poly K 4)) (prime : IsProjectiveIdeal I)
    (deg : DimDegree I 1 3) (points : Fin 7 ↪ ↥(idealPoints I))
    {F : Poly K 4} (hom : F.IsHomogeneous 2) (van : ∀ j, eval (points j).val.rep F = 0) : F ∈ I := by
  by_contra proper
  obtain ⟨fin,count⟩ := curve_proper_form_cut I prime deg F hom (by decide) proper
  let into (j : Fin 7) : ↥(idealPoints I ∩ hypersurface F) :=
    ⟨(points j).val,(points j).property,van j⟩
  have inj : Function.Injective into := fun i j eq ↦ points.injective (Subtype.ext (congrArg (fun x : ↥(idealPoints I ∩ hypersurface F) ↦ x.val) eq))
  let _ := fin.fintype
  have size := Nat.card_le_card_of_injective into inj
  rw [Nat.card_fin,Nat.card_coe_set_eq] at size
  omega

/-- Seven affine vectors in the original chart give seven distinct
projective points even over a field with infinitely many units. -/
theorem affineCubic_seven_or_small (I : Ideal (Poly K 4)) (prime : IsProjectiveIdeal I)
    (S : Set (Vec K 3)) (finite : S.Finite) (on : ∀ z ∈ S, Fin.cons 1 z ∈ zeroLocus K I) :
    S.ncard ≤ 6 ∨ Nonempty (Fin 7 ↪ ↥(idealPoints I)) := by
  classical
  by_cases small : S.ncard ≤ 6
  · exact Or.inl small
  let _ := finite.fintype
  have size : Fintype.card (Fin 7) ≤ Fintype.card S := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]; omega
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le size
  let v (z : S) : Vec K 4 := Fin.cons 1 z.val
  have nz (z : S) : v z ≠ 0 := fun h ↦ (one_ne_zero : (1:K) ≠ 0) (by simpa [v] using congrFun h 0)
  let q (z : S) := Projectivization.mk K (v z) (nz z)
  have mem (z : S) : q z ∈ idealPoints I := by
    obtain ⟨s,scale⟩ := Projectivization.exists_smul_eq_mk_rep K _ (nz z)
    change (q z).rep ∈ zeroLocus K I
    rw [← scale,Units.smul_def]
    exact homogeneous_zeroLocus_smul I prime.1 (on z.val z.property) _
  let put (z : S) : ↥(idealPoints I) := ⟨q z, mem z⟩
  have inj : Function.Injective put := by
    intro x y eq
    have same : q x = q y := congrArg Subtype.val eq
    obtain ⟨c,rep⟩ := (Projectivization.mk_eq_mk_iff' K ..).mp same
    have unit : c = 1 := by simpa [v] using congrFun rep 0
    rw [unit,one_smul] at rep
    exact Subtype.ext (funext fun i ↦ (congrFun rep i.succ).symm)
  exact Or.inr ⟨pick.trans ⟨put,inj⟩⟩

theorem projectedQuadric_eq_zero {I : Ideal (Poly K 4)} {A : Matrix (Fin 3) (Fin 4) ℤ}
    {G : Poly K 3} (kernel : RingHom.ker (projectionMap I A) = Ideal.span {G})
    (degree : G.totalDegree = 3) {Q : Poly K 3} (low : Q.totalDegree ≤ 2)
    (van : projectionMap I A Q = 0) : Q = 0 := by
  have mem : Q ∈ RingHom.ker (projectionMap I A) := van
  rw [kernel,Ideal.mem_span_singleton] at mem
  by_contra nz
  have := totalDegree_le_of_dvd_of_isDomain mem nz
  omega

theorem planeLinHom (a : Vec K 3) : (linForm a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ 1 fun i _ ↦ isHomogeneous_C_mul_X (a i) i

/-- Two coefficients for the term linear in the omitted variable,
together with six plane quadrics, give eight unknowns on seven points. -/
theorem spaceCubic_quadric_missing (I : Ideal (Poly K 4)) (prime : IsProjectiveIdeal I)
    (degree : DimDegree I 1 3) (points : Fin 7 ↪ ↥(idealPoints I))
    (A : Matrix (Fin 3) (Fin 4) ℤ) (G : Poly K 3)
    (kernel : RingHom.ker (projectionMap I A) = Ideal.span {G}) (degG : G.totalDegree = 3)
    (j : Fin 3) : ∃ (a : Vec K 3) (Q : Poly K 3), a ≠ 0 ∧ a j = 0 ∧ Q.IsHomogeneous 2 ∧
      X 3 * aeval (projectionForms A) (linForm a) + aeval (projectionForms A) Q ∈ I := by
  let V := homogeneousSubmodule (Fin 3) K 2
  let y (i : Fin 7) := intMap A (points i).val.rep
  let w (i : Fin 7) := (points i).val.rep 3
  let E : V × (Fin 2 → K) →ₗ[K] (Fin 7 → K) :=
    { toFun := fun v i ↦ eval (y i) v.1.val + w i * ∑ h, v.2 h * y i (j.succAbove h)
      map_add' := by
        intro b c
        funext i
        simp [Finset.sum_add_distrib,add_mul,mul_add]
        ring
      map_smul' := by
        intro c b
        funext i
        simp [smul_eq_mul,mul_assoc]
        ring }
  have kernelVec : ∃ v, E v = 0 ∧ v ≠ 0 := by
    by_contra! trivial
    have inj := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr trivial)
    have le := LinearMap.finrank_le_finrank_of_injective (f := E) inj
    rw [Module.finrank_prod,finrank_fin_fun,finrank_fin_fun,
      show finrank K V = 6 by
        rw [show V = homogeneousSubmodule (Fin 3) K 2 from rfl,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,Fintype.card_fin,Nat.multichoose_eq]
        decide] at le
    omega
  obtain ⟨⟨Q,c⟩,van,nz⟩ := kernelVec
  let a : Vec K 3 := j.insertNth (0:K) c
  let sub := aeval (R := K) (projectionForms (k := K) A)
  let F := X (3:Fin 4) * sub (linForm a) + sub Q.val
  have subst {t : ℕ} {H : Poly K 3} (h : H.IsHomogeneous t) : (sub H).IsHomogeneous t := by
    simpa only [one_mul,mul_one] using h.aeval (projectionForms A) (projectionForms_hom A)
  have homF : F.IsHomogeneous 2 := ((isHomogeneous_X K (3:Fin 4)).mul (subst (planeLinHom a))).add (subst Q.property)
  have ev (v : Vec K 4) (H : Poly K 3) : eval v (sub H) = eval (intMap A v) H := by
    change aeval v (aeval (projectionForms A) H) = aeval (intMap A v) H
    simp only [comp_aeval_apply,aeval_projectionForms]
  have mem : F ∈ I := sevenPoints_force_quadric I prime degree points homF (by
    intro i
    have vi := congrFun van i
    change eval (y i) Q.val + w i * ∑ h, c h * y i (j.succAbove h) = 0 at vi
    simp only [F,map_add,map_mul,eval_X,ev,linForm,map_sum,eval_C]
    change w i * (∑ l, a l * y i l) + eval (y i) Q.val = 0
    rw [Fin.sum_univ_succAbove _ j]
    simpa [a,add_comm] using vi)
  refine ⟨a,Q.val,?_,Fin.insertNth_apply_same ..,Q.property,mem⟩
  intro zero
  have nc : c = 0 := funext fun l ↦ by simpa [a] using congrFun zero (j.succAbove l)
  have qzero := projectedQuadric_eq_zero kernel degG Q.property.totalDegree_le (by
    change Ideal.Quotient.mk I (sub Q.val) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa [F,zero,linForm] using mem)
  exact nz (Prod.ext (Subtype.ext qzero) nc)

end DimensionGrowth
