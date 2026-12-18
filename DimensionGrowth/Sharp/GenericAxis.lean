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

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.AffinePlaneBezout
public import DimensionGrowth.Sharp.MovingPlane
public import DimensionGrowth.Sharp.PencilTest
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.AbsoluteIrreducibleSmoothPoint
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryFrameSpecialization
import Mathlib.Tactic

/-! Exact endpoint. Adapted from AffinePlaneBezout. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpPlane


variable {k : Type} [Field k] [CharZero k] {n d : ℕ}

theorem axis_degree {G : Poly k 3} (hom : G.IsHomogeneous d)
    (out : eval ![0,0,1] G ≠ 0) : (firstChart 1 G).totalDegree = d := by
  obtain ⟨le,recover⟩ := homogenized_firstChart hom
  apply le.antisymm
  by_contra! low
  apply out
  change eval (Fin.cons (0:k) ![0,1]) G = 0
  calc
    _ = eval (Fin.cons (0:k) ![0,1]) (homogenized (firstChart 1 G) d) :=
      congrArg _ recover.symm
    _ = 0 := by rw [homogenized_atZero,homogeneousComponent_eq_zero _ _ low,map_zero]

omit [CharZero k] in
theorem frame_value (z x y : Vec k n) (a b c : k) :
    ternaryFrameMap ![z,x,y] ![a,b,c] = fun j ↦ a*z j+(b*x j+c*y j) := by
  funext j
  simp [ternaryFrameMap,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

set_option maxHeartbeats 800000 in
theorem genericAxis {F : Poly k n} (hom : F.IsHomogeneous d) (irr : Irreducible F)
    (hd : 0 < d) (x y : Vec k n) (on : eval x F = 0) (out : eval y F ≠ 0)
    (sm : gradientAt F x ≠ 0) :
    let L := FractionRing (Poly k n)
    let ι := algebraMap (Poly k n) L
    let j := ι.comp C
    let z := fun i ↦ ι (X i)
    geoForm d (linearPullback (ternaryFrameMap ![z, j ∘ x, j ∘ y]) (MvPolynomial.map j F)) := by
  intro L ι j z
  let J := ternaryFrameMap ![z,j ∘ x,j ∘ y]
  let f := MvPolynomial.map j F
  let G := linearPullback J f
  have hx : J ![0,1,0] = j ∘ x := by unfold J; rw [frame_value]; simp [Function.comp_def]
  have hy : J ![0,0,1] = j ∘ y := by unfold J; rw [frame_value]; simp [Function.comp_def]
  have hz : J ![1,0,0] = z := by unfold J; rw [frame_value]; simp
  have homG : G.IsHomogeneous d := homogeneous_linearPullback _ (hom.map _)
  have chart : firstChart 1 G = MvPolynomial.map ι (pencil x y F) := by
    apply MvPolynomial.funext
    intro v
    rw [firstChart_eval,show G = linearPullback J f from rfl,eval_linearPullback,pencil_eval]
    have val : J (Fin.cons 1 v) = fun i ↦ ι (X i)+(v 0*ι (C (x i))+v 1*ι (C (y i))) := by
      have eq : (Fin.cons (1:L) v : Vec L 3) = ![1,v 0,v 1] := by funext i; fin_cases i <;> rfl
      unfold J
      rw [eq,frame_value]; simp only [one_mul]; rfl
    rw [val]
  have outside : eval ![0,0,1] G ≠ 0 := by
    unfold G f
    rw [eval_linearPullback,hy,← MvPolynomial.map_eval]
    exact (map_ne_zero j).mpr out
  have full := axis_degree homG outside
  have ip : Irreducible (firstChart 1 G) := by
    rw [chart]
    apply pencil_irreducible x y irr
    rw [chart] at full
    exact (hd.trans_eq full.symm).trans_le (Finset.sup_mono (support_map_subset _ _))
  have ig : Irreducible G := by
    have re := (homogenized_firstChart homG).2
    rw [← full] at re
    exact re ▸ homogenized_irreducible ip
  refine ⟨homG,geometric_irreducible_of_smoothRationalPoint G ig ![0,1,0] ?_ (i:=0) ?_⟩
  · unfold G f
    rw [eval_linearPullback,hx,← MvPolynomial.map_eval,on,map_zero]
  have der : pderiv 0 G = polar G ![1,0,0] := by simp [polar,Fin.sum_univ_three]
  rw [der,show G = linearPullback J f from rfl,polar_linearPullback,eval_linearPullback,hx,hz]
  let P : Poly k n := ∑ i, X i * C (eval x (pderiv i F))
  have np : P ≠ 0 := by
    intro h
    apply sm
    funext i
    have e := congrArg (eval (Pi.single i (1:k))) h
    simpa [P,Pi.single_apply,gradientAt] using e
  have eq : eval (j ∘ x) (polar f z) = ι P := by
    simp only [P,polar,smul_eq_C_mul,map_sum,map_mul,eval_C]
    apply Finset.sum_congr rfl
    intro i _
    change ι (X i) * eval _ (pderiv i (MvPolynomial.map j F)) = ι (X i)*j (eval x (pderiv i F))
    rw [pderiv_map,← MvPolynomial.map_eval]
  rw [eq]
  exact fun h ↦ np (IsFractionRing.injective (Poly k n) L (h.trans (map_zero ι).symm))

end DimensionGrowth.SharpPlane
