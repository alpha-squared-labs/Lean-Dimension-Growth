/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.CubicSurfacePencils
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import Mathlib.Algebra.MvPolynomial.Funext

/-! Parallel plane sections through the transverse axis at infinity. The
singular line, the intersection points and the exceptional lines may all
be geometric. The plane parameter itself can be taken in the ground field. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k E : Type} [Field k] [Field E]

def cubicInfinity (k : Type) [Field k] : Vec k 3 →ₗ[k] Vec k 4 where
  toFun x := Fin.cons 0 x
  map_add' x y := by funext i; cases i using Fin.cases <;> simp
  map_smul' c x := by funext i; cases i using Fin.cases <;> simp

theorem homogenized_cubicBoundary [Infinite k] (f : Poly k 3) :
    linearPullback (cubicInfinity k) (homogenized f 3) = homogeneousComponent 3 f := by
  apply MvPolynomial.funext
  intro x
  exact (eval_linearPullback ..).trans (homogenized_atZero f 3 x)

def cubicPencilAxis (a : Vec k 2) (j : k) :=
  (cubicInfinity k).comp (cubicPencilMap a j)

def cubicPencilPlaneMatrix (a : Vec k 2) (j h : k) : Matrix (Fin 4) (Fin 3) k :=
  ![![1,0,0],![0,a 0,1],![h,a 1,j],![0,1,0]]

abbrev cubicPencilPlane (a : Vec k 2) (j h : k) := (cubicPencilPlaneMatrix a j h).mulVecLin

theorem cubicPencilPlane_apply (a : Vec k 2) (j h : k) (q : Vec k 3) :
    cubicPencilPlane a j h q = ![q 0,a 0*q 1+q 2,a 1*q 1+j*q 2+h*q 0,q 1] := by
  funext i
  change (∑ l, cubicPencilPlaneMatrix a j h i l * q l) = _
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [cubicPencilPlaneMatrix]
  ring

theorem cubicPencilPlane_baseChange (ι : k →+* E) (a : Vec k 2) (j h : k) (F : Poly k 4) :
    MvPolynomial.map ι (linearPullback (cubicPencilPlane a j h) F) =
      linearPullback (cubicPencilPlane (ι ∘ a) (ι j) (ι h)) (MvPolynomial.map ι F) := by
  rw [linearPullback_baseChange,Matrix.toMatrix'_mulVecLin]
  have eq : (cubicPencilPlaneMatrix a j h).map ι = cubicPencilPlaneMatrix (ι ∘ a) (ι j) (ι h) := by
    ext i l
    change ι (cubicPencilPlaneMatrix a j h i l) = _
    fin_cases i <;> fin_cases l <;> simp [cubicPencilPlaneMatrix]
  rw [eq]

theorem cubicPencilPlane_injective (a : Vec k 2) (j h : k) : Function.Injective (cubicPencilPlane a j h) := by
  intro p q eq
  rw [cubicPencilPlane_apply,cubicPencilPlane_apply] at eq
  have z : p 1 = q 1 := congrFun eq 3
  have b : p 2 = q 2 := add_left_cancel (show a 0*q 1+p 2 = a 0*q 1+q 2 from z ▸ congrFun eq 1)
  funext i
  fin_cases i
  · exact congrFun eq 0
  · exact z
  · exact b

theorem cubicPencilPlane_axis (a : Vec k 2) (j h : k) (x : Vec k 2) :
    cubicPencilPlane a j h (Fin.cons 0 x) = cubicPencilAxis a j x := by
  rw [cubicPencilPlane_apply]
  have last : Fin.cons (α := fun _ : Fin 3 ↦ k) 0 x 2 = x 1 := by
    exact Fin.cons_succ (α := fun _ : Fin 3 ↦ k) 0 x (1 : Fin 2)
  funext i
  fin_cases i <;> simp [cubicPencilAxis,cubicInfinity,cubicPencilMap,last]

theorem cubicPencilAxis_rank (a : Vec k 2) (j : k) : finrank k (LinearMap.range (cubicPencilAxis a j)) = 2 := by
  have inj : Function.Injective (cubicPencilAxis a j) := by
    intro x y eq
    rw [← cubicPencilPlane_axis a j 0,← cubicPencilPlane_axis a j 0] at eq
    have same := cubicPencilPlane_injective a j 0 eq
    exact funext fun i ↦ congrFun same i.succ
  exact (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k)

theorem cubicPencilPlane_inter (a : Vec k 2) (j : k) {h l : k} (ne : h ≠ l) :
    LinearMap.range (cubicPencilPlane a j h) ⊓ LinearMap.range (cubicPencilPlane a j l) =
      LinearMap.range (cubicPencilAxis a j) := by
  apply le_antisymm
  · rintro y ⟨⟨p,hp⟩,⟨q,hq⟩⟩
    have eq := hp.trans hq.symm
    rw [cubicPencilPlane_apply,cubicPencilPlane_apply] at eq
    have w : p 0 = q 0 := congrFun eq 0
    have z : p 1 = q 1 := congrFun eq 3
    have b : p 2 = q 2 := add_left_cancel (show a 0*q 1+p 2 = a 0*q 1+q 2 from z ▸ congrFun eq 1)
    have row : a 1*p 1+j*p 2+h*p 0 = a 1*q 1+j*q 2+l*q 0 := congrFun eq 2
    rw [w,z,b] at row
    have zero : q 0 = 0 := (mul_eq_zero.mp (show (h-l)*q 0 = 0 by
      rw [sub_mul,sub_eq_zero]; exact add_left_cancel row)).resolve_left (sub_ne_zero.mpr ne)
    refine ⟨Fin.tail p,?_⟩
    rw [← cubicPencilPlane_axis a j h,← w.trans zero,Fin.cons_self_tail,hp]
  · rintro _ ⟨x,rfl⟩
    exact ⟨⟨_,cubicPencilPlane_axis a j h x⟩,⟨_,cubicPencilPlane_axis a j l x⟩⟩

/-- Any ambient singular vector pulls back to a singular vector of a linear section. -/
theorem singularPullback {m n : ℕ} (J : Vec k m →ₗ[k] Vec k n) {F : Poly k n} {x : Vec k m}
    (sing : J x ∈ singularCone F) : x ∈ singularCone (linearPullback J F) := by
  have grad : gradientAt F (J x) = 0 := funext sing.2
  exact (singular_linearPullback_iff ..).mpr ⟨sing.1,fun _ _ ↦ by simp [grad,dot]⟩

/-- No nonzero point on the selected axis is singular on the surface. -/
theorem cubicPencilAxis_avoids_singular {F : Poly k 4} (a : Vec k 2) (j : k)
    (transverse : ∀ x : Vec k 2, x ≠ 0 → eval (cubicPencilMap a j x) (linearPullback (cubicInfinity k) F) = 0 →
      eval (cubicPencilMap a j x) (polar (linearPullback (cubicInfinity k) F) (cubicPencilCentre a)) ≠ 0) :
    ∀ y ∈ LinearMap.range (cubicPencilAxis a j), y ∈ singularCone F → y = 0 := by
  rintro _ ⟨x,rfl⟩ sing
  by_contra nz
  have nx : x ≠ 0 := fun e ↦ nz (e ▸ map_zero _)
  have s := singularPullback (cubicInfinity k) (x := cubicPencilMap a j x) sing
  apply transverse x nx s.1
  simp only [polar,smul_eq_C_mul,map_sum,map_mul,eval_C,s.2,mul_zero,Finset.sum_const_zero]

/-- A rank-two singular subspace meets every parallel plane away from
infinity. Normalizing that intersection gives an affine singularity of
the equation in the plane's own coordinates. -/
theorem cubicPencilPlane_affineSingularity (F : Poly k 4) (a : Vec k 2) (j : k)
    (avoid : ∀ y ∈ LinearMap.range (cubicPencilAxis a j), y ∈ singularCone F → y = 0)
    (U : Submodule k (Vec k 4)) (rk : finrank k U = 2) (sing : (U : Set _) ⊆ singularCone F) (h : k) :
    (singularCone (firstChart 1 (linearPullback (cubicPencilPlane a j h) F))).Nonempty := by
  let J := cubicPencilPlane a j h
  let H := LinearMap.range J
  have hr : finrank k H = 3 := (LinearMap.finrank_range_of_inj (cubicPencilPlane_injective ..)).trans (finrank_fin_fun k)
  have dims := Submodule.finrank_sup_add_finrank_inf_eq U H
  have upper := Submodule.finrank_le (U ⊔ H)
  rw [finrank_fin_fun] at upper
  have nonzero : U ⊓ H ≠ ⊥ := by intro eq; rw [eq,finrank_bot,rk,hr] at dims; omega
  obtain ⟨y,inside,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonzero
  obtain ⟨q,hq⟩ := inside.2
  have nq : q 0 ≠ 0 := by
    intro z
    exact ny (avoid y ⟨Fin.tail q,by rw [← cubicPencilPlane_axis a j h,← z,Fin.cons_self_tail]; exact hq⟩ (sing inside.1))
  let r := (q 0)⁻¹ • q
  have one : r 0 = 1 := inv_mul_cancel₀ nq
  have scaled : J r ∈ U := by change J ((q 0)⁻¹ • q) ∈ U; rw [map_smul,hq]; exact U.smul_mem _ inside.1
  refine ⟨Fin.tail r,firstChart_singular _ _ _ ?_⟩
  rw [← one,Fin.cons_self_tail]
  exact singularPullback J (sing scaled)

end DimensionGrowth
