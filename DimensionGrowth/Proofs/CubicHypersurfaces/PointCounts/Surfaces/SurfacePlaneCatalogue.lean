/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveHyperplaneBertini
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLinePointPairs
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! Four members of a finite catalogue of graph planes cut integral
curves of the original degree and have empty projective intersection. -/

public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

def surfacePlaneShift (j : Fin 4) : Vec k 3 :=
  Fin.cases 0 (fun i ↦ Pi.single i 1) j

theorem graphPlane_head (w : Vec k 3) {x : Vec k 4} (hx : x∈(headGraphMap w).range) :
    headGraphMap w (Fin.tail x)=x := by
  obtain ⟨u,rfl⟩ := hx
  simp only [headGraphMap_apply,Fin.tail_cons]

/-- The zero direction and the three standard shifts produce planes
whose common vector intersection is zero for every starting slope. -/
theorem surfacePlaneShifts_separate (w : Vec k 3) (p : Point k 4) :
    ∃ j : Fin 4,p∉linearPoints (headGraphMap (w+surfacePlaneShift j)).range := by
  by_contra! all
  have value (j : Fin 4) : dot (w+surfacePlaneShift j) (Fin.tail p.rep)=p.rep 0 := by
    have eq := congrFun (graphPlane_head (w+surfacePlaneShift j) (all j)) 0
    simpa only [headGraphMap_apply,Fin.cons_zero] using eq
  have tail : Fin.tail p.rep=0 := by
    funext i
    have diff := (value i.succ).trans (value 0).symm
    simpa [surfacePlaneShift,dot,add_mul,Finset.sum_add_distrib,Pi.single_apply,ite_mul] using diff
  have head : p.rep 0=0 := (value 0).symm.trans (by simp [tail,dot])
  exact p.rep_ne_zero (funext (Fin.cases head (fun i ↦ congrFun tail i)))

/-- For each degree the list of slopes is chosen before the number
field and the surface, as an integer grid of dimension three and its
four standard translates. The grid size may depend on the degree. -/
theorem surfacePlaneCatalogue (δ : ℕ) (degree : 2≤δ) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [CharZero k] (F : Poly k 4), geoForm δ F →
      ∃ u : Fin 3 → Fin (D+1), ∀ j : Fin 4,
        geoForm δ (linearPullback (headGraphMap ((fun i ↦ ((u i).val:k))+surfacePlaneShift j)) F) := by
  obtain ⟨D,tests⟩ := projectiveHyperplaneGraph_boundedBertini 0 δ degree
  refine ⟨4*D,?_⟩
  intro k _ _ F geo
  obtain ⟨A,na,cap,good⟩ := tests k F geo
  let Q (j : Fin 4) := affineTranslate (surfacePlaneShift j) A
  have nonzero (j : Fin 4) : Q j≠0 := by
    intro zero
    apply na (MvPolynomial.funext fun x ↦ ?_)
    have point := affineTranslate_eval (surfacePlaneShift j) (x-surfacePlaneShift j) A
    change eval _ (Q j)=_ at point
    simpa only [zero,map_zero,sub_add_cancel] using point.symm
  have total : (∏ j : Fin 4,Q j).totalDegree≤4*D := (totalDegree_finsetProd _ _).trans (by
    simpa [Q] using
      Finset.sum_le_sum (s:=Finset.univ) (fun j _ ↦ (affineTranslate_degree (surfacePlaneShift j) A).le.trans cap))
  obtain ⟨u,hit⟩ := boundedPolynomialValue _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ nonzero j) total
  refine ⟨u,fun j ↦ good _ ?_⟩
  rw [map_prod] at hit
  exact (affineTranslate_eval (surfacePlaneShift j) (fun i ↦ ((u i).val:k)) A) ▸
    Finset.prod_ne_zero_iff.mp hit j (Finset.mem_univ j)

end DimensionGrowth
