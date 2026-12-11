/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionDegree
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.CurveLinearSections
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeHeights
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.Tactic

/-! Polynomial height loss and pullback of plane section equations for
curves of variable degree, in the original embedding over a number field. -/

public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- Explicit dependence on the maximum absolute matrix entry. -/
theorem intMap_polynomialHeight {K : Type} [Field K] [NumberField K] {m n h : ℕ}
    [Nonempty (Fin n)] (A : Matrix (Fin m) (Fin n) ℤ)
    (hOne : 1≤h) (small : ∀ i j, (A i j).natAbs≤h) (x : Vec K n) :
    Height.mulHeight (intMap A x) ≤ (n:ℝ)^Height.totalWeight K *
      (h:ℝ)^finrank ℚ K * Height.mulHeight x := by
  let z (u : Fin m × Fin n) : 𝓞 K := A u.1 u.2
  have arch (u) (v : InfinitePlace K) : v (z u:K) ≤ (h:ℝ) := by
    change v (A u.1 u.2:K) ≤ _
    rw [v.map_intCast,Int.norm_eq_abs,←Int.cast_abs,←Nat.cast_natAbs]
    exact_mod_cast small u.1 u.2
  have size := tupleHeight_le_house z (by exact_mod_cast hOne : (1:ℝ)≤h) arch
  have bnd := Height.mulHeight_linearMap_apply_le (fun u : Fin m × Fin n ↦ (A u.1 u.2:K)) x
  rw [Nat.card_fin] at bnd
  exact bnd.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left size (by positivity)) (Height.mulHeight_pos x).le)

/-- The centre of a finite homogeneous linear projection misses all
projective points defined over the original infinite field. -/
theorem finiteProjection_originalNonzero {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (I : Ideal (Poly K n)) (hi : IsProjectiveIdeal I) (A : Matrix (Fin m) (Fin n) ℤ)
    (fin : Module.Finite (projectionAlgebra I (projectionForms A)) (Poly K n ⧸ I))
    (p : Point K n) (hp : p∈idealPoints I) : intMap A p.rep≠0 := by
  intro zero
  obtain ⟨j,nz⟩ := Function.ne_iff.mp p.rep_ne_zero
  have inj : Function.Injective (fun a : K ↦ a • p.rep) :=
    fun _ _ eq ↦ mul_right_cancel₀ nz (congrFun eq j)
  apply Set.infinite_range_of_injective inj
  apply (projectionAlgebra_finite_fibre I (projectionForms A) fin (0:Vec K m)).subset
  rintro _ ⟨a,rfl⟩
  refine ⟨homogeneous_zeroLocus_smul I hi.1 hp a,fun i ↦ ?_⟩
  rw [aeval_projectionForms,intMap_scale,zero,smul_zero]

/-- A family of proper plane sections pulls back to proper sections of the
same degree, including cuts of degree above the plane curve degree. -/
theorem projectedCurve_properCoverCount {K : Type} [Field K] [NumberField K] {n δ r : ℕ}
    (I : Ideal (Poly K n)) (hi : IsProjectiveIdeal I) (degree : DimDegree I 1 δ)
    (A : Matrix (Fin 3) (Fin n) ℤ) (F : Poly K 3) (hom : F.IsHomogeneous δ)
    (kernel : RingHom.ker (projectionMap I A)=Ideal.span {F})
    (fin : Module.Finite (projectionAlgebra I (projectionForms A)) (Poly K n ⧸ I))
    {B T : ℝ} (height : ∀ p∈atHeight (idealPoints I) B, Height.mulHeight (intMap A p.rep)≤T)
    (cuts : Finset (Poly K 3)) (rpos : 0<r)
    (forms : ∀ H∈cuts, H.IsHomogeneous r ∧ ¬F∣H)
    (cover : ∀ y∈atHeight (hypersurface F) T, ∃ H∈cuts, y∈hypersurface H) :
    (atHeight (idealPoints I) B).ncard ≤ cuts.card*(r*δ) := by
  let sub := aeval (R:=K) (projectionForms (k:=K) A)
  have mem (H) : sub H∈I ↔ F∣H := by
    rw [←Ideal.mem_span_singleton,←kernel]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  have eval_sub (x : Vec K n) (H : Poly K 3) : eval x (sub H)=eval (intMap A x) H := by
    change aeval (R:=K) x (aeval (projectionForms A) H)=aeval (intMap A x) H
    simp only [comp_aeval_apply,aeval_projectionForms]
  let S := atHeight (idealPoints I) B
  have finite : S.Finite := atHeight_finite _ _
  let part (H : Poly K 3) := finite.toFinset.filter (·∈hypersurface (sub H))
  have budget (H) (hc : H∈cuts) : (part H).card≤r*δ := by
    obtain ⟨hH,properH⟩ := forms H hc
    have proper : sub H∉I := fun inside ↦ properH ((mem H).mp inside)
    have hsub : (sub H).IsHomogeneous r := by simpa using hH.aeval (projectionForms A) (projectionForms_hom A)
    obtain ⟨f,bnd⟩ := curve_proper_form_cut I hi degree _ hsub rpos proper
    apply (Finset.card_le_card (show part H ⊆ f.toFinset from fun p hp ↦ f.mem_toFinset.mpr
      ⟨(finite.mem_toFinset.mp (Finset.mem_filter.mp hp).1).1,(Finset.mem_filter.mp hp).2⟩)).trans
    exact (Set.ncard_eq_toFinset_card _ f).symm.le.trans bnd
  have incl : finite.toFinset ⊆ cuts.biUnion part := by
    intro p hp
    have on := finite.mem_toFinset.mp hp
    have nz := finiteProjection_originalNonzero I hi A fin p on.1
    let y := Projectivization.mk K (intMap A p.rep) nz
    obtain ⟨a,scale⟩ := Projectivization.exists_smul_eq_mk_rep K (intMap A p.rep) nz
    have val : eval (intMap A p.rep) F=0 := (eval_sub p.rep F).symm.trans
      (on.1 _ ((mem F).mpr dvd_rfl))
    have hy : y∈atHeight (hypersurface F) T := by
      refine ⟨?_,?_⟩
      · change eval (Projectivization.mk K _ nz).rep F=0
        rw [←scale,Units.smul_def,hom.eval_smul,val,mul_zero]
      · change (Projectivization.mk K _ nz).mulHeight≤T
        rw [Projectivization.mulHeight_mk]
        exact height p on
    obtain ⟨H,hH,van⟩ := cover y hy
    refine Finset.mem_biUnion.mpr ⟨H,hH,Finset.mem_filter.mpr ⟨hp,?_⟩⟩
    change eval (Projectivization.mk K _ nz).rep H=0 at van
    rw [←scale,Units.smul_def,(forms H hH).1.eval_smul] at van
    exact (eval_sub p.rep H).trans ((mul_eq_zero.mp van).resolve_left (pow_ne_zero _ a.ne_zero))
  rw [Set.ncard_eq_toFinset_card _ finite]
  apply (Finset.card_le_card incl).trans (Finset.card_biUnion_le.trans _)
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using Finset.sum_le_sum budget

/-- When the equation of the plane image generates the projected
ideal, every nonzero homogeneous cut of smaller degree pulls back to
a proper cut on the original curve. Counting there costs rδ per cut. -/
theorem projectedCurve_coverCount {K : Type} [Field K] [NumberField K] {n δ r : ℕ}
    (I : Ideal (Poly K n)) (hi : IsProjectiveIdeal I) (degree : DimDegree I 1 δ)
    (A : Matrix (Fin 3) (Fin n) ℤ) (F : Poly K 3) (hom : F.IsHomogeneous δ) (nf : F≠0)
    (kernel : RingHom.ker (projectionMap I A)=Ideal.span {F})
    (fin : Module.Finite (projectionAlgebra I (projectionForms A)) (Poly K n ⧸ I))
    {B T : ℝ} (height : ∀ p∈atHeight (idealPoints I) B, Height.mulHeight (intMap A p.rep)≤T)
    (cuts : Finset (Poly K 3)) (rpos : 0<r) (less : r<δ)
    (forms : ∀ H∈cuts, H≠0 ∧ H.IsHomogeneous r)
    (cover : ∀ y∈atHeight (hypersurface F) T, ∃ H∈cuts, y∈hypersurface H) :
    (atHeight (idealPoints I) B).ncard ≤ cuts.card*(r*δ) := by
  apply projectedCurve_properCoverCount I hi degree A F hom kernel fin height cuts rpos _ cover
  intro H hH
  obtain ⟨nz,h⟩ := forms H hH
  exact ⟨h,fun dvd ↦ less.not_ge ((hom.totalDegree nf).symm.trans_le
    ((totalDegree_le_of_dvd_of_isDomain dvd nz).trans h.totalDegree_le))⟩

end DimensionGrowth
