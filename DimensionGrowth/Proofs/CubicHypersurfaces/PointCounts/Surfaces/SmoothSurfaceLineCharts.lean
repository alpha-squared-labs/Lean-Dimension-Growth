/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
public import DimensionGrowth.Proofs.Algebra.Polynomials.IsolatedPolynomialZeros
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuadraticSyzygy
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! On a cubic surface, each line disjoint from the projective singular set
is an isolated point of the line scheme. The Grassmann-chart Jacobian maps
a deformation to the linear syzygy of the two binary normal quadrics. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Matrix
namespace DimensionGrowth

variable {k : Type} [Field k]
local notation "ChartIndex" => (Fin 2 ⊕ Fin 2 ≃ Fin 4)

private theorem test_eval (e : ChartIndex) (w : Vec k 4) (h : Vec k 2) (F : Poly k 4) :
    eval w (aeval (lineTestVector e h) F) = eval (chartSectionMap e w h) F := by
  change aeval (R := k) w (aeval _ F) = _
  rw [comp_aeval_apply,aeval_eq_eval]
  exact congrArg (fun z ↦ eval z F) (funext (lineTestVector_eval e w h))

private theorem test_gradient (e : ChartIndex) (w : Vec k 4) (h : Vec k 2) (F : Poly k 4) (i j : Fin 2) :
    gradientAt (aeval (lineTestVector e h) F) w (finProdFinEquiv (i,j)) =
      h i * gradientAt F (chartSectionMap e w h) (e (.inr j)) := by
  classical
  have coord (l : Fin 4) : eval w (pderiv (finProdFinEquiv (i,j)) (lineTestVector e h l)) =
      if l = e (.inr j) then h i else 0 := by
    obtain ⟨l,rfl⟩ := e.surjective l
    cases l with
    | inl a => simp [lineTestVector]
    | inr b =>
      by_cases eq : b = j
      · subst b
        fin_cases i <;> fin_cases j <;> simp [lineTestVector,Fin.sum_univ_two,pderiv_X]
      · simp [lineTestVector,pderiv_X,eq]
  change eval w (pderiv _ (aeval _ F)) = _
  rw [pderiv_aeval,map_sum]
  simp only [map_mul,coord,test_eval,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact mul_comm _ _

private def avoidsSurfaceSingularities (F : Poly k 4) (U : Submodule k (Vec k 4)) : Prop :=
  ∀ x ∈ U, x ∈ singularCone F → x = 0

private theorem normalQuadrics_no_common_zero [Infinite k] (e : ChartIndex) (w : Vec k 4) (F : Poly k 4)
    (onLine : LinearMap.range (chartSectionMap e w) ∈ surfaceLines F)
    (good : avoidsSurfaceSingularities F (LinearMap.range (chartSectionMap e w))) (h : Vec k 2)
    (normal : ∀ j : Fin 2, gradientAt F (chartSectionMap e w h) (e (.inr j)) = 0) : h = 0 := by
  let L := chartSectionMap e w
  let x := L h
  have tangent (i : Fin 2) : gradientAt F x (e (.inl i)) = 0 := by
    let v : Vec k 2 := Pi.single i 1
    have van := polar_vanishes_on_subspace onLine.2 (LinearMap.mem_range_self L v) x (LinearMap.mem_range_self L h)
    rw [eval_polar_eq_dot_gradient] at van
    change (∑ j, L v j * gradientAt F x j) = 0 at van
    rw [← e.sum_comp, Fintype.sum_sum_type] at van
    have left (j) : L v (e (.inl j)) = v j := by simp [L,chartSectionMap,chartVector]
    have right (j) : gradientAt F x (e (.inr j)) = 0 := normal j
    simp only [left,right,mul_zero,Finset.sum_const_zero,add_zero] at van
    simpa [v,Pi.single_apply,ite_mul] using van
  have sing : x ∈ singularCone F := by
    refine ⟨onLine.2 _ (LinearMap.mem_range_self L h),fun j ↦ ?_⟩
    obtain ⟨j,rfl⟩ := e.surjective j
    cases j with
    | inl i => exact tangent i
    | inr i => exact normal i
  exact chartSectionMap_injective e w ((good x (LinearMap.mem_range_self L h) sing).trans L.map_zero.symm)

/-- In a fixed Grassmann chart the parameters of lines avoiding all singular
projective points are finite, without any hypothesis on the other lines. -/
theorem smoothSurfaceLineChart_finite [IsAlgClosed k] (F : Poly k 4) (hom : F.IsHomogeneous 3) (e : ChartIndex) :
    {w : Vec k 4 | LinearMap.range (chartSectionMap e w) ∈ surfaceLines F ∧
      ∀ x ∈ LinearMap.range (chartSectionMap e w), x ∈ singularCone F → x = 0}.Finite := by
  let S := {w : Vec k 4 | LinearMap.range (chartSectionMap e w) ∈ surfaceLines F}
  refine finite_of_trivial_tangent S _ ?_ ?_
  · exact fun _ h ↦ h.1
  rintro w ⟨line,avoid⟩ t ht
  let L := chartSectionMap e w
  let Q (j : Fin 2) := linearPullback L (pderiv (e (.inr j)) F)
  let A (j : Fin 2) := linForm (fun i : Fin 2 ↦ t (finProdFinEquiv (i,j)))
  have quad (j) : (Q j).IsHomogeneous 2 := homogeneous_linearPullback L hom.pderiv
  have linear (j) : (A j).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun i _ ↦ isHomogeneous_C_mul_X _ i)
  have eq : A 0*Q 0 + A 1*Q 1 = 0 := by
    apply MvPolynomial.funext
    intro h
    let g : Poly k 4 := aeval (lineTestVector e h) F
    have member : g ∈ vanishingIdeal k S := by
      intro z hz
      change eval z g = 0
      exact (test_eval e z h F).trans (hz.2 _ (LinearMap.mem_range_self _ _))
    have val := ht g member
    change (∑ j, gradientAt g w j * t j) = 0 at val
    rw [← (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).sum_comp, Fintype.sum_prod_type] at val
    simp only [g,test_gradient,Fin.sum_univ_two] at val
    simp only [map_add,map_mul,map_zero,A,Q,linForm,eval_C,eval_X,eval_linearPullback,Fin.sum_univ_two]
    change _ + _ = 0
    dsimp only [gradientAt,L] at *
    linear_combination val
  have roots (x : Vec k 2) (f : eval x (Q 0) = 0) (g : eval x (Q 1) = 0) : x = 0 := by
    apply normalQuadrics_no_common_zero e w F line avoid
    intro j
    fin_cases j
    · exact (eval_linearPullback L x _).symm.trans f
    · exact (eval_linearPullback L x _).symm.trans g
  obtain ⟨zero₀,zero₁⟩ := binaryQuadrics_linearSyzygy (quad 0) (quad 1) roots (linear 1).totalDegree_le eq
  funext j
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).surjective j
  have zero : A j = 0 := by fin_cases j; exact zero₀; exact zero₁
  have val := congrArg (eval (Pi.single i (1:k))) zero
  fin_cases i <;> simpa [A,linForm,Pi.single_apply,mul_ite] using val

/-- Finitely many chart parameter sets cover all the lines disjoint from
the projective singularities of a cubic surface. -/
theorem cubicSurface_smoothLines_finite [IsAlgClosed k] (F : Poly k 4) (hom : F.IsHomogeneous 3) :
    {U ∈ surfaceLines F | ∀ x ∈ U, x ∈ singularCone F → x = 0}.Finite := by
  let good (e : ChartIndex) := {w : Vec k 4 | LinearMap.range (chartSectionMap e w) ∈ surfaceLines F ∧
    ∀ x ∈ LinearMap.range (chartSectionMap e w), x ∈ singularCone F → x = 0}
  let image (e : ChartIndex) := (fun w ↦ LinearMap.range (chartSectionMap e w)) '' good e
  have finite (e) : (image e).Finite := (smoothSurfaceLineChart_finite F hom e).image _
  apply (Set.finite_iUnion finite).subset
  rintro U ⟨line,avoid⟩
  obtain ⟨e,w,rfl,_⟩ := subspace_frameChart (r := 2) (s := 2) rfl U line.1
  exact Set.mem_iUnion.mpr ⟨e,w,⟨line,avoid⟩,rfl⟩

end DimensionGrowth
