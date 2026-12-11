/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.CurveLinearSections
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionPlanePoints
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GeometricComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.ComponentDegrees
import DimensionGrowth.Proofs.Algebra.Polynomials.DegreeOneSubspace
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima

/-! A degree-two integral curve with three independent rational vector
directions is geometrically integral and its geometric cone is contained
in the plane spanned by its rational points. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Two distinct geometric components of an integral degree-two curve each
have degree one. All rational points are in the first of these lines. -/
theorem degreeTwoCurve_geometricallyPrime {K : Type} [Field K] [CharZero K] {n : ℕ}
    (I : Ideal (Poly K n)) (prime : IsProjectiveIdeal I) (degree : DimDegree I 1 2)
    (rank : 3 ≤ finrank K (Submodule.span K (Projectivization.rep '' idealPoints I))) :
    primeGeometric I := by
  classical
  by_contra nonprime
  have : I.IsPrime := prime.2.1
  let ι := algebraMap K (Alg K)
  let J := I.map (MvPolynomial.map ι)
  obtain ⟨P,hP,Q,hQ,ne⟩ := distinct_geometric_minimalPrimes I nonprime
  obtain ⟨prP,a,_,pa,degP⟩ := geometricComponent_degree I prime degree P hP
  obtain ⟨prQ,b,_,pb,degQ⟩ := geometricComponent_degree I prime degree Q hQ
  let Ps : Fin 2 → Ideal (Poly (Alg K) n) := ![P,Q]
  let es : Fin 2 → ℕ := ![a,b]
  have total := componentDegree_sum_le J ((dimDegree_map_coefficients ι I prime.1).mpr degree)
    Ps (fun i ↦ by fin_cases i; exact hP.le; exact hQ.le)
    (fun i ↦ by fin_cases i; exact prP; exact prQ)
    (fun i j ij ↦ by
      fin_cases i <;> fin_cases j
      · exact (ij rfl).elim
      · exact fun h ↦ ne (h.antisymm (hQ.2 hP.1 h))
      · exact fun h ↦ ne ((hP.2 hQ.1 h).antisymm h)
      · exact (ij rfl).elim)
    es (fun i ↦ by fin_cases i; exact degP; exact degQ)
  have sum : a+b ≤ 2 := by simpa [es,Fin.sum_univ_two] using total
  obtain ⟨W,dim,eq⟩ := degreeOne_projective_subspace P prP (show DimDegree P 1 1 by simpa [show a = 1 by omega] using degP)
  have sub : Submodule.span K (Projectivization.rep '' idealPoints I) ≤ rationalPart W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q,hq,rfl⟩
    change extendVec ι q.rep ∈ W
    change extendVec ι q.rep ∈ (W : Set (Vec (Alg K) n))
    rw [← eq]
    exact rationalPoint_mem_geometricComponent I P hP hq
  have le := Submodule.finrank_mono (baseSpace_rationalPart_le W)
  rw [baseSpace_finrank,dim] at le
  exact (by decide : ¬3 ≤ 1+1) ((rank.trans (Submodule.finrank_mono sub)).trans le)

/-- The linear equation of the rational plane is in the curve ideal.
If the cut were proper, at most two rational points would span it. -/
theorem degreeTwoCurve_planeEquation {K : Type} [Field K] [NumberField K]
    (I : Ideal (Poly K 4)) (prime : IsProjectiveIdeal I) (degree : DimDegree I 1 2)
    (rank : finrank K (Submodule.span K (Projectivization.rep '' idealPoints I)) = 3) :
    ∃ y : Vec K 4, y ≠ 0 ∧ linForm y ∈ I := by
  let U := Submodule.span K (Projectivization.rep '' idealPoints I)
  obtain ⟨y,ny,ker,_⟩ := hyperplane_exists_normal U rank
  refine ⟨y,ny,?_⟩
  have on (q : Point K 4) (hq : q ∈ idealPoints I) : q ∈ hypersurface (linForm y) := by
    have my : q.rep ∈ LinearMap.ker (dotProductEquiv K _ y) := ker ▸ Submodule.subset_span ⟨q,hq,rfl⟩
    change eval q.rep (linForm y) = 0
    simpa [linForm,dotProduct] using (show dotProduct y q.rep = 0 from my)
  by_contra proper
  have hom : (linForm y).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun i _ ↦ isHomogeneous_C_mul_X (y i) i)
  obtain ⟨finite,count⟩ := curve_proper_linear_cut I prime degree (linForm y) hom proper
  rw [Set.inter_eq_left.mpr (fun q hq ↦ on q hq)] at finite count
  have le := finrank_span_le_ncard (R := K) _ (finite.image Projectivization.rep)
  have size := (le.trans (Set.ncard_image_le finite)).trans count
  omega

end DimensionGrowth
