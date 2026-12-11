/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.SpecialFibreProjection
public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.DegreeDropHeight
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension
import Mathlib.Algebra.MvPolynomial.Funext

/-! When the primitive projected equation retains its affine degree,
its nonzero top form cuts the two-dimensional target at infinity.
Finiteness of the projection on the special fibre gives the dimension
hypothesis on the *source* required by the ordinary boundary-depth theorem. -/

public noncomputable section
open MvPolynomial NumberField
namespace DimensionGrowth

theorem zeroLocus_complexity {E : Type} [Field E] {n : ℕ} (J : Ideal (Poly E n)) :
    ∃ b, complexity (zeroLocus E J) b := by
  classical
  obtain ⟨s,hs⟩ := J.fg_of_isNoetherianRing
  let U : Chart E n := ⟨s.toList,[]⟩
  obtain ⟨b,h⟩ := U.exists_bound
  refine ⟨n+b+1,?_⟩
  have eq : zeroLocus E J = U.carrier := by
    rw [← hs,zeroLocus_span]
    ext x
    simp [U,Chart.carrier,aeval_eq_eval]
  exact eq ▸ Chart.complexity_carrier h

/-- The actual special infinity cone has dimension at most one if
the plane image is finite on the special fibre and its degree-e
equation has nonzero restriction to the line at infinity. -/
theorem projectedSpecial_boundaryDimension {K k : Type} [Field K] [NumberField K] [Field k]
    (I : Ideal (Poly K 4)) (red : Integers K →+* k) (u : ℤ × ℤ) (H : Poly (Integers K) 3)
    (relation : MvPolynomial.map (algebraMap (Integers K) K) H ∈ RingHom.ker (projectionMap I (boundaryCentreMatrix u)))
    (finite : Module.Finite (projectionAlgebra (integralClosureEquations I red) (projectionForms (boundaryCentreMatrix u)))
      (Poly k 4 ⧸ integralClosureEquations I red))
    (top : firstChart 0 (geometric (MvPolynomial.map red H)) ≠ 0) :
    dimAtMost {z ∈ zeroLocus (Alg k) (integralClosureEquations I red) | z 0 = 0} 1 := by
  let E := Alg k
  let A := boundaryCentreMatrix u
  let J := integralClosureEquations I red
  let S := {z ∈ zeroLocus E J | z 0 = 0}
  let M := J.map (MvPolynomial.map (algebraMap k E))
  have eq : S = zeroLocus E (M ⊔ Ideal.span {X 0}) := by
    ext z
    rw [mem_zeroLocus_principalSection,show zeroLocus E M = zeroLocus E J from zeroLocus_extend_coefficients J]
    simp only [eval_X]; rfl
  have cs : ∃ b, complexity S b := eq ▸ zeroLocus_complexity _
  let L (i : Fin 2) := projectionForms (k := E) A i.succ
  have val (z : Vec E 4) (i : Fin 2) : eval z (L i) = intMap A z i.succ := by
    simp [L,projectionForms,linForm,intMap]
  have fib (y : Vec E 2) : {z | z ∈ S ∧ ∀ i, eval z (L i) = y i}.Finite := by
    apply (projectionAlgebra_finite_fibre J (projectionForms A) finite (Fin.cons 0 y)).subset
    intro z hz
    refine ⟨hz.1.1,fun j ↦ ?_⟩
    rw [aeval_projectionForms]
    cases j using Fin.cases with
    | zero => exact ((congrFun (boundaryCentreMatrix_apply u z) 0).trans hz.1.2)
    | succ j => exact (val z j).symm.trans (hz.2 j)
  have dim := constructible_fibre_dimension S cs L (e := 0) (fun y ↦ dimAtMost_zero_of_finite (fib y))
  let F := geometric (MvPolynomial.map red H)
  have sub : (fun z i ↦ eval z (L i)) '' S ⊆ {y | eval y (firstChart 0 F) = 0} := by
    rintro _ ⟨z,hz,rfl⟩
    have image : Fin.cons (0:E) (fun i ↦ eval z (L i)) = intMap A z := by
      funext j
      cases j using Fin.cases with
      | zero => exact hz.2.symm.trans (congrFun (boundaryCentreMatrix_apply u z) 0).symm
      | succ j => exact val z j
    change eval _ (firstChart 0 F) = 0
    rw [firstChart_eval,image]
    exact specialFibre_projectionRelation I red A H relation hz.1
  exact dimAtMost_of_affineDim_le (d := 1) S ((by simpa using dim :
    affineDim S ≤ affineDim ((fun z i ↦ eval z (L i)) '' S)).trans
      ((affineDim_mono sub).trans (affineDim_le_of_dimAtMost (d := 1) (hypersurface_dimAtMost top))))

/-- Full affine degree after reduction supplies the nonzero binary top
form. The residue field may be finite. -/
theorem fullReduction_boundaryDimension {K k : Type} [Field K] [NumberField K] [Field k]
    (I : Ideal (Poly K 4)) (red : Integers K →+* k) (u : ℤ × ℤ) (H : Poly (Integers K) 3)
    {e : ℕ} (hom : H.IsHomogeneous e) (pos : 0 < e)
    (relation : MvPolynomial.map (algebraMap (Integers K) K) H ∈ RingHom.ker (projectionMap I (boundaryCentreMatrix u)))
    (finite : Module.Finite (projectionAlgebra (integralClosureEquations I red) (projectionForms (boundaryCentreMatrix u)))
      (Poly k 4 ⧸ integralClosureEquations I red))
    (full : (firstChart 1 (MvPolynomial.map red H)).totalDegree = e) :
    dimAtMost {z ∈ zeroLocus (Alg k) (integralClosureEquations I red) | z 0 = 0} 1 := by
  let E := Alg k
  let F := geometric (MvPolynomial.map red H)
  let g := firstChart 1 F
  have eq : MvPolynomial.map (algebraMap k E) (firstChart 1 (MvPolynomial.map red H)) = g := by
    rw [firstChart_map,map_one]; rfl
  have degree : g.totalDegree = e := by
    rw [← eq]; simpa only [totalDegree,support_map_of_injective _ (algebraMap k E).injective] using full
  have nz : g ≠ 0 := fun h ↦ (Nat.ne_of_gt pos) (by simpa [h] using degree.symm)
  have recover : homogenized g e = F := (homogenized_firstChart ((hom.map red).map (algebraMap k E))).2
  have on : firstChart 0 F = homogeneousComponent e g := by
    apply MvPolynomial.funext
    intro y
    rw [firstChart_eval,← recover]
    exact homogenized_atZero g e y
  apply projectedSpecial_boundaryDimension I red u H relation finite
  exact on ▸ degree ▸ leadingPart_ne_zero nz

end DimensionGrowth
