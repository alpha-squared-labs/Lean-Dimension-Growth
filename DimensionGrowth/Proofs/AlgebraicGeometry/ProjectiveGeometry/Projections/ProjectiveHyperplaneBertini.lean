/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.GenericHyperplaneBertini
public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.ProjectedIntegralEquation
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.AffinePlaneBezout
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Funext

/-! A projective hyperplane written as a graph. On its first retained
coordinate chart the substitution is the affine pencil with its intercept
among the free coefficients. Equality of the degrees lifts irreducibility
back to the homogeneous equation. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n d : ℕ}

/-- The eliminated first coordinate is the indicated linear form in all
of the retained coordinates. -/
def headGraphMap (w : Vec k n) : Vec k n →ₗ[k] Vec k (n+1) :=
  LinearMap.pi (Fin.cons (∑ i, w i • LinearMap.proj i) (fun i ↦ LinearMap.proj i))

theorem headGraphMap_apply (w x : Vec k n) : headGraphMap w x = Fin.cons (dot w x) x := by
  funext i
  cases i using Fin.cases <;> simp [headGraphMap,dot,LinearMap.sum_apply]

private theorem graph_firstChart [Infinite k] (w : Vec k (n+1)) (F : Poly k ((n+1)+1)) :
    firstChart 1 (linearPullback (headGraphMap w) F) = parallelHyperplaneSlice (Fin.tail w) (w 0)
      (firstChart 1 (rename (Equiv.swap (0 : Fin ((n+1)+1)) (0 : Fin (n+1)).succ) F)) := by
  apply MvPolynomial.funext
  intro x
  rw [firstChart_eval,eval_linearPullback,headGraphMap_apply,parallelHyperplaneSlice_eval,firstChart_eval,eval_rename]
  apply congrArg (fun z ↦ eval z F)
  have value : dot w (Fin.cons 1 x) = w 0 + eval x (linForm (Fin.tail w)) := by
    simp [dot,linForm,Fin.sum_univ_succ,Fin.tail]
  rw [value]
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      have ne : i.succ.succ ≠ (0 : Fin (n+1)).succ := fun h ↦ Fin.succ_ne_zero i (Fin.succ_inj.mp h)
      rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) ne]
      rfl

/-- The defining equation of a good principal open in the hyperplane
graph chart has degree bounded before the field and the hypersurface. -/
theorem projectiveHyperplaneGraph_boundedBertini (n d : ℕ) (degree : 2≤d) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [Infinite k] (F : Poly k ((((n+1)+1)+1)+1)),
      geoForm d F → ∃ A : Poly k (((n+1)+1)+1),
        A≠0 ∧ A.totalDegree≤D ∧ ∀ w, eval w A≠0 → geoForm d (linearPullback (headGraphMap w) F) := by
  obtain ⟨D,test⟩ := finiteFieldGenericHyperplane_test ((n+1)+1) d (by omega)
  refine ⟨D,?_⟩
  intro k _ _ F form
  let e := Equiv.swap (0 : Fin ((((n+1)+1)+1)+1)) (0 : Fin (((n+1)+1)+1)).succ
  let G := rename e F
  let ι := algebraMap k (Alg k)
  have homG : G.IsHomogeneous d := form.1.rename_isHomogeneous
  have irrG : Irreducible G := (MulEquiv.irreducible_iff (renameEquiv k e)).mpr form.irreducible
  have geoG : Irreducible (geometric G) := by
    change Irreducible (map ι (rename e F))
    rw [map_rename]
    exact (MulEquiv.irreducible_iff (renameEquiv (Alg k) e)).mpr form.2
  let g := firstChart 1 G
  have dg : g.totalDegree = d := firstChart_degree_of_irreducible homG irrG degree
  have chartMap {m : ℕ} (f : Poly k (m+1)) : geometric (firstChart 1 f)=firstChart 1 (geometric f) := by
    change map ι (firstChart 1 f)=_
    rw [firstChart_map,map_one]
    rfl
  have geo : Irreducible (geometric g) := (chartMap G) ▸
    firstChart_irreducible (homG.map ι) geoG (by omega)
      (firstChart_degree_of_irreducible (homG.map ι) geoG degree)
  obtain ⟨A,na,cap,good⟩ := test k g dg.le ((genericHyperplaneSlice_totalDegree g).trans dg)
    (genericHyperplaneSlice_irreducible (dg ▸ degree) geo)
  refine ⟨A,na,cap,fun w hw ↦ ?_⟩
  let h := linearPullback (headGraphMap w) F
  have hh : h.IsHomogeneous d := homogeneous_linearPullback _ form.1
  have chart : firstChart 1 h = parallelHyperplaneSlice (Fin.tail w) (w 0) g := graph_firstChart w F
  obtain ⟨full,prime⟩ := good w hw
  rw [←chart] at full prime
  have fullGeometric : (firstChart 1 (geometric h)).totalDegree=d := by
    rw [←chartMap]
    simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using full
  rw [chartMap] at prime
  have recover := (homogenized_firstChart (hh.map ι)).2
  rw [←fullGeometric] at recover
  refine ⟨hh,?_⟩
  change Irreducible (map ι h)
  rw [←recover]
  exact homogenized_irreducible prime

/-- A principal open of the graph chart of projective hyperplanes on
which an integral hypersurface keeps its homogeneous degree and is
integral. The ambient projective dimension is at least three. -/
theorem projectiveHyperplaneGraph_bertini [IsAlgClosed k] {F : Poly k ((((n+1)+1)+1)+1)}
    (hom : F.IsHomogeneous d) (irr : Irreducible F) (degree : 2 ≤ d) :
    ∃ A : Poly k (((n+1)+1)+1), A ≠ 0 ∧ ∀ w, eval w A ≠ 0 →
      Irreducible (linearPullback (headGraphMap w) F) ∧ (linearPullback (headGraphMap w) F).totalDegree = d := by
  obtain ⟨_,test⟩ := projectiveHyperplaneGraph_boundedBertini n d degree
  let e : k ≃+* Alg k := RingEquiv.ofBijective (algebraMap k (Alg k)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  have geo : Irreducible (geometric F) := (MulEquiv.irreducible_iff (mapEquiv _ e)).mpr irr
  obtain ⟨A,na,_,good⟩ := test k F ⟨hom,geo⟩
  exact ⟨A,na,fun w hw ↦ ⟨(good w hw).irreducible,(good w hw).1.totalDegree (good w hw).irreducible.ne_zero⟩⟩

end DimensionGrowth
