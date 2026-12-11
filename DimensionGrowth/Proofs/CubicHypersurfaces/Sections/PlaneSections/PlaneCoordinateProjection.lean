/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.CurveLinearSections
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Dual

/-! Projection along a coordinate axis transverse to a plane of the curve.
The affine coordinates other than the pivot pass unchanged to the image.
Multiplication by the pivot clears the inverse map over any coefficient ring. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

def planeProjectionIndex (j : Fin 3) : Fin 3 → Fin 4 :=
  Fin.cons (Fin.last 3) (fun h ↦ (j.succAbove h).castSucc)

def planeCoordinateMatrix (j : Fin 3) : Matrix (Fin 3) (Fin 4) ℤ :=
  of fun h i ↦ if i = planeProjectionIndex j h then 1 else 0

theorem planeCoordinateMatrix_eval {k : Type*} [Field k] (j : Fin 3) (z : Vec k 4) :
    intMap (planeCoordinateMatrix j) z = z ∘ planeProjectionIndex j := by
  funext i
  simp [intMap,planeCoordinateMatrix,ite_mul]

def planeGraphLift {R : Type*} [CommRing R] (w : Vec R 4) (j : Fin 3) (z : Vec R 3) : Vec R 4 :=
  Fin.snoc (j.insertNth (-(∑ h, w (planeProjectionIndex j h)*z h))
    (fun h ↦ w j.castSucc*z h.succ)) (w j.castSucc*z 0)

private theorem splitPlaneSum {R : Type*} [AddCommMonoid R] (z : Fin 4 → R) (j : Fin 3) :
    ∑ i, z i = z j.castSucc + ∑ h, z (planeProjectionIndex j h) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succAbove (f := fun i : Fin 3 ↦ z i.castSucc) j,
    Fin.sum_univ_succ (f := fun h ↦ z (planeProjectionIndex j h))]
  simp only [planeProjectionIndex,Fin.cons_zero,Fin.cons_succ]; abel

theorem planeGraphLift_recover {R : Type*} [CommRing R] (w z : Vec R 4) (j : Fin 3)
    (on : ∑ i, w i*z i = 0) : planeGraphLift w j (z ∘ planeProjectionIndex j) = w j.castSucc • z := by
  rw [splitPlaneSum _ j] at on
  funext i
  induction i using Fin.lastCases with
  | last => simp only [planeGraphLift,Fin.snoc_last,Function.comp_apply,planeProjectionIndex,Fin.cons_zero,Pi.smul_apply,smul_eq_mul]
  | cast i =>
    induction i using j.succAboveCases with
    | x => simpa only [planeGraphLift,Fin.snoc_castSucc,Fin.insertNth_apply_same,Function.comp_apply,Pi.smul_apply,smul_eq_mul] using (eq_neg_of_add_eq_zero_left on).symm
    | p i => simp only [planeGraphLift,Fin.snoc_castSucc,Fin.insertNth_apply_succAbove,Function.comp_apply,planeProjectionIndex,Fin.cons_succ,Pi.smul_apply,smul_eq_mul]

theorem planeGraphLift_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (w : Vec R 4) (j : Fin 3) (z : Vec R 3) :
    φ ∘ planeGraphLift w j z = planeGraphLift (φ ∘ w) j (φ ∘ z) := by
  funext i; induction i using Fin.lastCases with
  | last => simp only [Function.comp_apply,planeGraphLift,Fin.snoc_last,map_mul]
  | cast i => induction i using j.succAboveCases <;> simp [planeGraphLift]

/-- When the pivot coefficient is nonzero, deleting it gives an
isomorphism onto the coordinate ring of the image. In particular the
image equation retains the degree and geometric integrality of the curve. -/
theorem planeCoordinateProjection_equation {K : Type} [Field K] [CharZero K] {e : ℕ}
    (I : Ideal (Poly K 4)) (pr : IsProjectiveIdeal I) (geom : primeGeometric I) (curve : DimDegree I 1 e)
    (w : Vec K 4) (j : Fin 3) (pivot : w j.castSucc ≠ 0) (plane : linForm w ∈ I) :
    let A := planeCoordinateMatrix j
    ∃ G : Poly K 3, RingHom.ker (projectionMap I A) = Ideal.span {G} ∧ geoForm e G ∧ projectionGeometry I A G := by
  intro A
  let : I.IsPrime := pr.2.1
  let R := Poly K 4 ⧸ I
  let q := Ideal.Quotient.mkₐ K I
  let B := projectionAlgebra I (projectionForms (k := K) A)
  have coord (h : Fin 3) : q (X (planeProjectionIndex j h)) ∈ B := by
    have form : projectionForms (k := K) A h = X (planeProjectionIndex j h) := by
      simp [projectionForms,linForm,A,planeCoordinateMatrix,ite_mul,apply_ite]
    rw [← form]
    exact Algebra.subset_adjoin ⟨h,rfl⟩
  have all (i : Fin 4) : q (X i) ∈ B := by
    induction i using Fin.lastCases with
    | last => exact coord 0
    | cast i =>
      induction i using j.succAboveCases with
      | p h => exact coord h.succ
      | x =>
        have eq : ∑ l, algebraMap K R (w l)*q (X l) = 0 := calc
          _ = ∑ l, q (C (w l)*X l) := Finset.sum_congr rfl fun l _ ↦ by rw [map_mul,← q.commutes]; rfl
          _ = q (linForm w) := (map_sum q _ _).symm
          _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr plane
        rw [splitPlaneSum _ j] at eq
        have member : -(∑ h, algebraMap K R (w (planeProjectionIndex j h))*q (X (planeProjectionIndex j h))) ∈ B :=
          B.neg_mem (B.sum_mem (fun h _ ↦ B.mul_mem (B.algebraMap_mem _) (coord h)))
        rw [← eq_neg_of_add_eq_zero_left eq] at member
        have cancel := B.mul_mem (B.algebraMap_mem (w j.castSucc)⁻¹) member
        change algebraMap K R ((w j.castSucc)⁻¹)*(algebraMap K R (w j.castSucc)*q (X j.castSucc)) ∈ B at cancel
        rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ pivot,map_one,one_mul] at cancel
  have whole (r : R) : r ∈ B := by
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective r
    change q f ∈ B
    induction f using MvPolynomial.induction_on with
    | C a => exact B.algebraMap_mem a
    | add f g hf hg => exact (q.map_add f g) ▸ B.add_mem hf hg
    | mul_X f i hf => exact (q.map_mul f (X i)) ▸ B.mul_mem hf (all i)
  have fin : Module.Finite B R := Module.Finite.of_surjective (Algebra.linearMap B R)
    (fun r ↦ ⟨⟨r,whole r⟩,rfl⟩)
  have cond : ∃ b : B, b ≠ 0 ∧ ∀ r : R, b.val*r ∈ B := ⟨1,one_ne_zero,fun r ↦ whole _⟩
  obtain ⟨G,ker,form⟩ := finiteProjection_equation I pr geom curve A fin cond
  exact ⟨G,ker,form,projectionGeometry_of_conductor I pr A G ker fin cond⟩

/-- If a conic has more than two rational points, a linear equation
over the ground field vanishes on its entire projective model. -/
theorem degreeTwoCurve_points_or_plane {K : Type} [Field K]
    (I : Ideal (Poly K 4)) (prime : IsProjectiveIdeal I) (curve : DimDegree I 1 2) :
    ((idealPoints I).Finite ∧ (idealPoints I).ncard ≤ 2) ∨ ∃ w : Vec K 4, w ≠ 0 ∧ linForm w ∈ I := by
  let U := Submodule.span K (Projectivization.rep '' idealPoints I)
  have proper : U ≠ ⊤ := by
    intro top
    have rank : finrank K U ≤ 2+1 := curve_rationalSpan_rank I prime curve
    rw [top,finrank_top,finrank_fin_fun] at rank; omega
  obtain ⟨v,_,outside⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr proper)
  obtain ⟨l,nl,van⟩ := U.exists_dual_map_eq_bot_of_notMem outside inferInstance
  let w := (dotProductEquiv K (Fin 4)).symm l
  have lw : dotProductEquiv K _ w = l := LinearEquiv.apply_symm_apply ..
  have nw : w ≠ 0 := fun z ↦ nl (by rw [← lw,z,map_zero]; rfl)
  by_cases mem : linForm w ∈ I
  · exact Or.inr ⟨w,nw,mem⟩
  have hom : (linForm w).IsHomogeneous 1 := (homogeneousSubmodule (Fin 4) K 1).sum_mem
    fun j _ ↦ (isHomogeneous_X K j).C_mul _
  have cut := curve_proper_linear_cut I prime curve _ hom mem
  have sub (p : Point K 4) (hp : p ∈ idealPoints I) : p ∈ hypersurface (linForm w) := by
    have hx : l p.rep ∈ U.map l := ⟨p.rep,Submodule.subset_span ⟨p,hp,rfl⟩,rfl⟩
    rw [van,Submodule.mem_bot,← lw] at hx
    simpa [hypersurface,linForm,dotProduct] using hx
  rw [Set.inter_eq_left.mpr sub] at cut
  exact Or.inl cut

end DimensionGrowth
