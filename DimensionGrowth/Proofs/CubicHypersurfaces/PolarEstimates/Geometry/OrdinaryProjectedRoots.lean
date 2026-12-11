/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.BoundaryRootLifts
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.OrdinaryBoundaryProjection
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedSpecialBoundary
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.DescentHeight
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import TauCeti.Algebra.Polynomial.Homogenize.Evaluation

/-! For the ordinary tangent-coordinate model, construct the splitting
prime, all root lifts, and the unit row for the actual projection.
Full affine degree of the reduced image equation supplies the infinity
dimension hypothesis on the source. -/

public noncomputable section
open NumberField Matrix Polynomial
namespace DimensionGrowth

/-- For a homogeneous image equation of positive degree, all of its boundary
multiplicity lies in the affine root chart exactly when [0:1:0] is absent. -/
theorem projectedInfinity_degree_iff {K : Type} [Field K] {e : ℕ} (pos : 0 < e)
    {G : Poly K 3} (hom : G.IsHomogeneous e) :
    (projectedInfinityPolynomial G).natDegree = e ↔ MvPolynomial.eval ![0,1,0] G ≠ 0 := by
  let F := firstChart 0 G
  have linear (i : Fin 3) : ((Fin.cons (MvPolynomial.C (0:K)) MvPolynomial.X :
      Fin 3 → Poly K 2) i).IsHomogeneous 1 := by
    cases i using Fin.cases with
    | zero => simpa using (MvPolynomial.isHomogeneous_zero (σ := Fin 2) (R := K) 1)
    | succ j => exact MvPolynomial.isHomogeneous_X K j
  have hF : F.IsHomogeneous e := by
    simpa only [F,firstChart,one_mul,mul_one] using hom.aeval _ linear
  let p := projectedInfinityPolynomial G
  have comp : (MvPolynomial.aeval (R := K) ![(X : K[X]),1]).comp (firstChart (n := 2) 0) =
      MvPolynomial.aeval (R := K) ![0,X,1] := by
    ext1 i
    cases i using Fin.cases with
    | zero => simp [firstChart]
    | succ j => simp [firstChart]
  have dehom : MvPolynomial.aeval ![X,1] F = p := DFunLike.congr_fun comp G
  obtain ⟨f,hf,recover,_⟩ := binaryForm_univariate F hF
  have eq : p = f := by rw [← dehom,← recover,aeval_homogenize_X_one f hf]
  have le : p.natDegree ≤ e := eq ▸ hf
  have coeff : MvPolynomial.eval ![0,1,0] G = p.coeff e := by
    change MvPolynomial.eval (Fin.cons (0:K) ![1,0]) G = _
    rw [← firstChart_eval]
    change MvPolynomial.eval ![1,0] F = _
    rw [← homogenize_eq_of_isHomogeneous hF dehom]
    simpa only [MvPolynomial.aeval_eq_eval,Algebra.algebraMap_self_apply] using
      (Polynomial.aeval_homogenize_one_zero (A := K) p e)
  change p.natDegree = e ↔ _
  rw [coeff]
  constructor
  · intro deg
    have np : p ≠ 0 := fun h ↦ (Nat.ne_of_gt pos) (by simpa [h] using deg.symm)
    exact deg ▸ leadingCoeff_ne_zero.mpr np
  · exact fun ne ↦ le.antisymm (le_natDegree_of_ne_zero ne)

/-- In the ordinary tangent frame the second projection row misses the
common reduced boundary. A rational point of the image outside the affine
root chart would lift over K and contradict primitivity at the base prime. -/
theorem ordinaryBoundary_excludesPole {K k : Type} [Field K] [NumberField K] [Field k] [Fintype k]
    (red : Integers K →+* k) (sur : Function.Surjective red) (ch : 5 < ringChar k)
    (π : Integers K) (zero : red π = 0) (simple : π ∉ (RingHom.ker red)^2)
    (q c : Poly (Integers K) 3) (hq : q.IsHomogeneous 2) (hc : c.IsHomogeneous 3)
    (ordinary : ∀ x : Vec (Alg k) 2, x ≠ 0 →
      MvPolynomial.eval (Fin.snoc x 0) (geometric (MvPolynomial.map red q)) ≠ 0 ∨
      MvPolynomial.eval (Fin.snoc x 0) (geometric (MvPolynomial.map red c)) ≠ 0)
    (I : Ideal (Poly K 4)) (hi : IsProjectiveIdeal I) (geom : primeGeometric I) {e : ℕ}
    (degree : DimDegree I 1 e) (small : e ≤ 4)
    (model : MvPolynomial.map (algebraMap (Integers K) K) (boundaryModel π q c) ∈ I)
    (infty : dimAtMost {z ∈ MvPolynomial.zeroLocus (Alg k) (integralClosureEquations I red) | z 0 = 0} 1)
    (u : ℤ × ℤ) (row : (u.2:k) ≠ 0) (G : Poly K 3)
    (projection : projectionGeometry I (boundaryCentreMatrix u) G)
    (separate : let S := spaceCurveBoundary (I.map (MvPolynomial.map (algebraMap K (Alg K))))
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        (projectedBoundaryPair u p.rep) 0*(projectedBoundaryPair u q.rep) 1 ≠
        (projectedBoundaryPair u p.rep) 1*(projectedBoundaryPair u q.rep) 0) :
    MvPolynomial.eval ![0,1,0] G ≠ 0 := by
  intro pole
  obtain ⟨w,on,im,_⟩ := rationalBoundary_preimage I hi geom u G projection separate
    (y := ![1,0]) (fun h ↦ one_ne_zero (congrFun h 0)) pole
  rw [boundaryCentreMatrix_apply] at im
  have first : w 0 = 0 := congrFun im 0
  have num : w 1-(u.1:K)*w 3 = 1 := congrFun im 1
  have den : w 2-(u.2:K)*w 3 = 0 := congrFun im 2
  let P := RingHom.ker red
  let : P.IsMaximal := RingHom.ker_isMaximal_of_surjective red sur
  obtain ⟨z,a,_,scale,primitive⟩ := primePrimitiveTuple w (fun h ↦ by simp [h] at num) P (NeZero.ne P)
  have z0 : z 0 = 0 := RingOfIntegers.coe_injective (by simpa [first] using scale 0)
  have scaled : (fun i ↦ (z i : K)) = a • w := funext scale
  have depth := ordinaryBoundaryDepth K k red π q c I e sur ch zero simple hq hc ordinary hi geom degree small
    model infty K (RingHom.id _) (fun _ ↦ rfl) P z 1 inferInstance (by simp [P]) le_rfl
    (by rw [pow_one]; exact zero) z0 primitive (scaled ▸ homogeneous_zeroLocus_smul I hi.1 on a)
  rw [pow_one] at depth
  have z1 := Ideal.IsPrime.mem_of_pow_mem (inferInstance : P.IsPrime) 2 depth.1
  have z2 := Ideal.IsPrime.mem_of_pow_mem (inferInstance : P.IsPrime) 2 depth.2
  have denom : z 2 = (u.2:Integers K)*z 3 := by
    apply RingOfIntegers.coe_injective
    change (z 2:K) = ((u.2:Integers K):K)*(z 3:K)
    have cast : ((u.2:Integers K):K) = (u.2:K) := map_intCast (algebraMap (Integers K) K) _
    rw [cast]
    rw [scale,scale,sub_eq_zero.mp den]
    ring
  have slope : (u.2:Integers K) ∉ P := fun h ↦ row (by simpa [P,RingHom.mem_ker] using h)
  have z3 := (Ideal.IsPrime.mem_or_mem (inferInstance : P.IsPrime) (denom ▸ z2)).resolve_left slope
  obtain ⟨i,ni⟩ := primitive
  fin_cases i
  · exact ni (z0 ▸ P.zero_mem)
  · exact ni z1
  · exact ni z2
  · exact ni z3

theorem ordinaryProjectedRoots_chart {K k : Type} [Field K] [NumberField K] [Field k] [Fintype k]
    (red : Integers K →+* k) (sur : Function.Surjective red) (ch : 5 < ringChar k)
    (π : Integers K) (zero : red π = 0) (simple : π ∉ (RingHom.ker red)^2)
    (q c : Poly (Integers K) 3) (hq : q.IsHomogeneous 2) (hc : c.IsHomogeneous 3)
    (ordinary : ∀ x : Vec (Alg k) 2, x ≠ 0 →
      MvPolynomial.eval (Fin.snoc x 0) (geometric (MvPolynomial.map red q)) ≠ 0 ∨
      MvPolynomial.eval (Fin.snoc x 0) (geometric (MvPolynomial.map red c)) ≠ 0)
    (I : Ideal (Poly K 4)) (hi : IsProjectiveIdeal I) (geom : primeGeometric I) {e : ℕ}
    (degree : DimDegree I 1 e) (pos : 0 < e) (small : e ≤ 4)
    (model : MvPolynomial.map (algebraMap (Integers K) K) (boundaryModel π q c) ∈ I)
    (u : ℤ × ℤ) (row : (u.2:k) ≠ 0) (G : Poly K 3) (projection : projectionGeometry I (boundaryCentreMatrix u) G)
    (np : projectedInfinityPolynomial G ≠ 0) (H : Poly (Integers K) 3) (hom : H.IsHomogeneous e)
    (relation : MvPolynomial.map (algebraMap (Integers K) K) H ∈ RingHom.ker (projectionMap I (boundaryCentreMatrix u)))
    (finite : Module.Finite (projectionAlgebra (integralClosureEquations I red) (projectionForms (boundaryCentreMatrix u)))
      (Poly k 4 ⧸ integralClosureEquations I red))
    (full : (firstChart 1 (MvPolynomial.map red H)).totalDegree = e) :
    projectedBoundaryChart (projectedInfinityPolynomial G) (RingHom.ker red) := by
  obtain ⟨L,fd,split,lifts⟩ := projectedBoundary_commonField I u G projection np
  let : NumberField L := NumberField.of_module_finite K L
  let P := RingHom.ker red
  let : P.IsMaximal := RingHom.ker_isMaximal_of_surjective red sur
  let Q : P.primesOver (Integers L) := Classical.choice inferInstance
  have nQ : Q.val ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver (NeZero.ne P) Q.property
  let S := Localization.AtPrime Q.val
  let M : Matrix (Fin 2) (Fin 3) S := !![1,0,-(u.1:S); 0,1,-(u.2:S)]
  have under : Q.val.comap (algebraMap (Integers K) (Integers L)) = P :=
    (Ideal.LiesOver.over (P := Q.val) (p := P)).symm
  have outside : (u.2:Integers L) ∉ Q.val := by
    intro mem
    apply row
    have hp : (u.2:Integers K) ∈ P := under ▸
      (show algebraMap (Integers K) (Integers L) (u.2:Integers K) ∈ Q.val by simpa using mem)
    simpa [P,RingHom.mem_ker] using hp
  have unit : IsUnit (M 1 2) := by
    have iu := IsLocalization.map_units S (⟨(u.2:Integers L),outside⟩ : Q.val.primeCompl)
    change IsUnit (-(u.2:S))
    exact (show IsUnit (u.2:S) by simpa using iu).neg
  have dim := fullReduction_boundaryDimension I red u H hom pos relation finite full
  apply ordinaryProjection_boundaryChart red sur ch π zero simple q c hq hc ordinary I hi geom degree small
    model dim _ L Q.val nQ split M unit
  intro x root
  obtain ⟨w,on,im⟩ := lifts x root
  rw [boundaryCentreMatrix_apply] at im
  have first : w 0 = 0 := congrFun im 0
  have numerator : w 1-(u.1:L)*w 3 = x := congrFun im 1
  have denominator : w 2-(u.2:L)*w 3 = 1 := congrFun im 2
  have nw : w ≠ 0 := by intro h; simp [h] at denominator
  refine ⟨w,nw,first,on,?_⟩
  simpa [M,mulVec,dotProduct,Fin.sum_univ_three,sub_eq_add_neg] using
    (show x*(w 2-(u.2:L)*w 3) = w 1-(u.1:L)*w 3 by rw [numerator,denominator,mul_one])

/-- In the displayed tangent model, full affine degree after reduction
supplies both hypotheses on the root chart used in the factor-height
estimate. This also covers a repeated boundary point. -/
theorem ordinaryProjectedRoots_fullDegree {K k : Type} [Field K] [NumberField K] [Field k] [Fintype k]
    (red : Integers K →+* k) (sur : Function.Surjective red) (ch : 5 < ringChar k)
    (π : Integers K) (zero : red π = 0) (simple : π ∉ (RingHom.ker red)^2)
    (q c : Poly (Integers K) 3) (hq : q.IsHomogeneous 2) (hc : c.IsHomogeneous 3)
    (ordinary : ∀ x : Vec (Alg k) 2, x ≠ 0 →
      MvPolynomial.eval (Fin.snoc x 0) (geometric (MvPolynomial.map red q)) ≠ 0 ∨
      MvPolynomial.eval (Fin.snoc x 0) (geometric (MvPolynomial.map red c)) ≠ 0)
    (I : Ideal (Poly K 4)) (hi : IsProjectiveIdeal I) (geom : primeGeometric I) {e : ℕ}
    (degree : DimDegree I 1 e) (pos : 0 < e) (small : e ≤ 4)
    (model : MvPolynomial.map (algebraMap (Integers K) K) (boundaryModel π q c) ∈ I)
    (u : ℤ × ℤ) (row : (u.2:k) ≠ 0) (G : Poly K 3) (hG : G.IsHomogeneous e)
    (projection : projectionGeometry I (boundaryCentreMatrix u) G)
    (separate : let S := spaceCurveBoundary (I.map (MvPolynomial.map (algebraMap K (Alg K))))
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        (projectedBoundaryPair u p.rep) 0*(projectedBoundaryPair u q.rep) 1 ≠
        (projectedBoundaryPair u p.rep) 1*(projectedBoundaryPair u q.rep) 0)
    (H : Poly (Integers K) 3) (hom : H.IsHomogeneous e)
    (relation : MvPolynomial.map (algebraMap (Integers K) K) H ∈ RingHom.ker (projectionMap I (boundaryCentreMatrix u)))
    (finite : Module.Finite (projectionAlgebra (integralClosureEquations I red) (projectionForms (boundaryCentreMatrix u)))
      (Poly k 4 ⧸ integralClosureEquations I red))
    (full : (firstChart 1 (MvPolynomial.map red H)).totalDegree = e) :
    (projectedInfinityPolynomial G).natDegree = e ∧
      projectedBoundaryChart (projectedInfinityPolynomial G) (RingHom.ker red) := by
  have dim := fullReduction_boundaryDimension I red u H hom pos relation finite full
  have deg := (projectedInfinity_degree_iff pos hG).mpr (ordinaryBoundary_excludesPole red sur ch π zero simple
    q c hq hc ordinary I hi geom degree small model dim u row G projection separate)
  have np : projectedInfinityPolynomial G ≠ 0 := fun h ↦ (Nat.ne_of_gt pos) (by simpa [h] using deg.symm)
  exact ⟨deg,ordinaryProjectedRoots_chart red sur ch π zero simple q c hq hc ordinary I hi geom degree pos small
    model u row G projection np H hom relation finite full⟩

end DimensionGrowth
