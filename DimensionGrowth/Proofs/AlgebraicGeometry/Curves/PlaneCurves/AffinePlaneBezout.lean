/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.PlaneIntersection
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.Funext

/-! Plane Bézout on the original affine chart, with the same degrees as
the affine equations. It also counts the singular points excluded from
the determinant calculation in characteristic zero. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Infinite k]

private theorem firstChart_homogenized {n : ℕ} (g : Poly k n) :
    firstChart 1 (homogenized g g.totalDegree) = g :=
  MvPolynomial.funext fun x ↦ (firstChart_eval ..).trans (homogenized_atOne g le_rfl x)

theorem homogenized_irreducible {n : ℕ} {g : Poly k n} (irr : Irreducible g) :
    Irreducible (homogenized g g.totalDegree) := by
  let F := homogenized g g.totalDegree
  have recov : firstChart 1 F = g := firstChart_homogenized g
  have nz : F ≠ 0 := fun z ↦ irr.ne_zero (recov.symm.trans (by rw [z,map_zero]))
  have dF := (homogenized_homogeneous g g.totalDegree).totalDegree nz
  have deg (u : Poly k (n+1)) : (firstChart 1 u).totalDegree ≤ u.totalDegree :=
    (totalDegree_aeval_le (D := 1) u (f := Fin.cons (C (1:k)) (X : Fin n → Poly k n))
      (fun j _ ↦ by cases j using Fin.cases <;> simp)).trans_eq (mul_one _)
  refine ⟨fun u ↦ irr.not_isUnit (recov ▸ u.map (firstChart (1:k))),?_⟩
  intro u v fac
  change F = u*v at fac
  have nprod : u*v ≠ 0 := fac ▸ nz
  have eq : g = firstChart 1 u * firstChart 1 v := by rw [← recov,fac,map_mul]
  have nfg := eq ▸ irr.ne_zero
  have d1 := totalDegree_mul_of_isDomain (left_ne_zero_of_mul nprod) (right_ne_zero_of_mul nprod)
  have d2 := totalDegree_mul_of_isDomain (left_ne_zero_of_mul nfg) (right_ne_zero_of_mul nfg)
  rw [← fac,dF] at d1
  rw [← eq] at d2
  have du := deg u
  have dv := deg v
  have unit (p : Poly k (n+1)) (np : p ≠ 0) (dp : p.totalDegree = 0) : IsUnit p := by
    have z := totalDegree_eq_zero_iff_eq_C.mp dp
    have nc : p.coeff 0 ≠ 0 := fun h ↦ np (by rw [z,h,map_zero])
    exact z ▸ nc.isUnit.map C
  rcases irr.isUnit_or_isUnit eq with hu | hv
  · exact Or.inl (unit u (left_ne_zero_of_mul nprod) (by
      have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2; omega))
  · exact Or.inr (unit v (right_ne_zero_of_mul nprod) (by
      have := (isUnit_iff_totalDegree_of_isReduced.mp hv).2; omega))

theorem affinePlaneIntersection_card (f G : Poly k 2) (irr : Irreducible f) (proper : ¬ f ∣ G)
    (S : Finset (Vec k 2)) (vanish : ∀ x ∈ S, eval x f = 0 ∧ eval x G = 0) :
    S.card ≤ f.totalDegree*G.totalDegree := by
  let z (x : Vec k 2) : Vec k 3 := Fin.cons 1 x
  have nz (x) : z x ≠ 0 := fun h ↦ (one_ne_zero : (1:k) ≠ 0) (by simpa [z] using congrFun h 0)
  let pt (x : Vec k 2) := Projectivization.mk k (z x) (nz x)
  have inj : Function.Injective pt := by
    intro x y h
    obtain ⟨a,scale⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp h
    have one : a = 1 := by simpa [z,Pi.smul_apply] using congrFun scale 0
    rw [one,one_smul] at scale
    exact funext fun j ↦ (congrFun scale j.succ).symm
  let F := homogenized f f.totalDegree
  let H := homogenized G G.totalDegree
  have nd : ¬ F ∣ H := fun dvd ↦ proper (by
    simpa only [F,H,firstChart_homogenized] using map_dvd (firstChart (1:k)) dvd)
  have on (p : Poly k 2) (van : ∀ x ∈ S, eval x p = 0) :
      ∀ x ∈ S.image pt, x ∈ hypersurface (homogenized p p.totalDegree) := by
    rintro _ hit
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hit
    obtain ⟨u,scale⟩ := Projectivization.exists_smul_eq_mk_rep k _ (nz x)
    change eval (Projectivization.mk k (z x) (nz x)).rep _ = 0
    rw [← scale,Units.smul_def,(homogenized_homogeneous ..).eval_smul,
      show eval (z x) (homogenized p p.totalDegree) = _ from homogenized_atOne p le_rfl x,van x hx,mul_zero]
  have count := projectivePlaneIntersection_card (homogenized_homogeneous ..) (homogenized_irreducible irr)
    (homogenized_homogeneous ..) nd (S.image pt) (on f fun x hx ↦ (vanish x hx).1)
    (on G fun x hx ↦ (vanish x hx).2)
  simpa only [Finset.card_image_of_injective _ inj] using count

theorem affinePlaneSingular_card [CharZero k] (f : Poly k 2) (irr : Irreducible f) (deg : 0 < f.totalDegree)
    (S : Finset (Vec k 2)) (sing : ∀ x ∈ S, eval x f = 0 ∧ ∀ j, eval x (pderiv j f) = 0) :
    S.card ≤ f.totalDegree*(f.totalDegree-1) := by
  obtain ⟨j,nj⟩ : ∃ j, pderiv j f ≠ 0 := by
    by_contra! h
    obtain ⟨c,eq⟩ := forall_pderiv_eq_zero_iff.mp h
    simp [eq] at deg
  have diff := totalDegree_pderiv_le j f
  have nd : ¬ f ∣ pderiv j f := fun dv ↦ by
    have low := totalDegree_le_of_dvd_of_isDomain dv nj
    omega
  exact (affinePlaneIntersection_card f _ irr nd S fun x hx ↦ ⟨(sing x hx).1,(sing x hx).2 j⟩).trans
    (Nat.mul_le_mul_left _ diff)

end DimensionGrowth
