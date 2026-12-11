/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexRankCertificate
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.IntegralPlaneRankCertificate
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights

/-! The original saturated section vertex and the vertex of the
reduced hyperplane section agree outside a single bounded certificate. -/

public noncomputable section
open Matrix Module NumberField MvPolynomial
namespace DimensionGrowth

private theorem integralKernel_reduction {K k : Type} [Field K] [NumberField K] [Field k] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (𝓞 K)) (E : Submodule K (Vec K n))
    (original : (A.map (algebraMap (𝓞 K) K)).mulVecLin.ker=E) (φ : 𝓞 K →+* k)
    (rows : (A.map (algebraMap (𝓞 K) K)).rank ≤ (A.map φ).rank)
    (frame : finrank K E ≤ finrank k (integralPlaneReduction E φ)) :
    integralPlaneReduction E φ=(A.map φ).mulVecLin.ker := by
  let ι := algebraMap (𝓞 K) K
  have sub : integralPlaneReduction E φ ≤ (A.map φ).mulVecLin.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,inE,rfl⟩
    have ground : (A.map ι) *ᵥ (fun j ↦ (u j:K))=0 :=
      show (fun j ↦ (u j:K))∈(A.map ι).mulVecLin.ker from original.symm ▸ inE
    have zero (i) : (A *ᵥ u) i=0 := by
      apply RingOfIntegers.coe_injective (K:=K)
      simpa [mulVec,dotProduct,RingOfIntegers.coe_eq_algebraMap,ι] using congrFun ground i
    apply funext
    intro i
    simpa [mulVec,dotProduct] using congrArg φ (zero i)
  apply Submodule.eq_of_le_of_finrank_le sub
  have s := (A.map ι).mulVecLin.finrank_range_add_finrank_ker
  have t := (A.map φ).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun,original] at s
  rw [finrank_range_mulVecLin,finrank_fin_fun] at t
  change (A.map ι).rank+finrank K E=n at s
  change (A.map φ).rank+finrank k (A.map φ).mulVecLin.ker=n at t
  change (A.map ι).rank ≤ (A.map φ).rank at rows
  exact (show finrank k (A.map φ).mulVecLin.ker ≤ finrank K E by omega).trans frame

/-- The given original cubic and rational hyperplane share a single
certificate in all residue realizations. Its norm is bounded in terms
of the coefficient box and both original Plücker heights. -/
theorem sectionVertex_saturatedCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) :
    ∃ d ≥ (1:ℝ), ∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)) (B : ℝ), 2 ≤ B →
      let f := MvPolynomial.map (algebraMap (𝓞 K) K) F
      let E := sectionVertexSpace f H
      F.IsHomogeneous 3 → largeCoefficients f (A*B^(19/25:ℝ)) → finrank K H+1=n →
      planeHeight H ≤ A*B^A → planeHeight E ≤ A*B^A →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ) ≤ B^d ∧
        ∀ (k : Type) [Field k] [NeZero (2:k)] (φ : 𝓞 K →+* k), φ z≠0 →
          integralPlaneReduction E φ=sectionVertexSpace (MvPolynomial.map φ F) (integralPlaneReduction H φ) := by
  obtain ⟨t,ht,normals⟩ := hyperplane_integralNormal K n A
  obtain ⟨u,_,coefCap⟩ := constant_times_power_bound A (19/25)
  obtain ⟨v,_,spaceCap⟩ := constant_times_power_bound A A
  obtain ⟨l,hl,frames⟩ := integralPlane_rankCertificate K n v
  obtain ⟨e,equations⟩ := sectionVertex_rankCertificate K n
  let w := max u t
  have wt : t ≤ w := le_max_right ..
  have hw := ht.trans wt
  refine ⟨w*e+t+l,by linarith [mul_nonneg (zero_le_one.trans hw) (Nat.cast_nonneg e)],?_⟩
  intro F H B big f E hom coeff dim high height
  let ι := algebraMap (𝓞 K) K
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have wide : 2 ≤ B^w := big.trans (by simpa using Real.rpow_le_rpow_of_exponent_le bo hw)
  obtain ⟨a,i,ni,ker,box,szI⟩ := normals B big H dim high
  obtain ⟨y,ny,szY,lattice⟩ := frames B big E (height.trans (spaceCap B big))
  have coeffBox (j) (hj : j∈F.support) : integralWidth (F.coeff j:K) (B^w) := by
    have mem : j∈f.support := by simpa only [f,support_map_of_injective F RingOfIntegers.coe_injective] using hj
    have h : integralWidth (F.coeff j:K) (A*B^(19/25:ℝ)) := by simpa only [f,coeff_map] using coeff j mem
    exact ⟨h.1,fun v ↦ (h.2 v).trans ((coefCap B big).trans (Real.rpow_le_rpow_of_exponent_le bo (le_max_left ..)))⟩
  obtain ⟨z,nz,szZ,minors⟩ := equations F a (B^w) wide hom coeffBox (fun j ↦ ⟨(box j).1,fun v ↦
    ((box j).2 v).trans (Real.rpow_le_rpow_of_exponent_le bo wt)⟩)
  have total : ((Ideal.span {z*a i*y}).absNorm:ℝ) ≤ B^(w*e+t+l) := by
    rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,←Ideal.span_singleton_mul_span_singleton,
      map_mul,Nat.cast_mul,Real.rpow_add bp,Real.rpow_add bp,Real.rpow_mul_natCast bp.le]
    exact mul_le_mul (mul_le_mul szZ szI (Nat.cast_nonneg _) (pow_nonneg (Real.rpow_nonneg bp.le _) _)) szY
      (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (Real.rpow_nonneg bp.le _) _) (Real.rpow_nonneg bp.le _))
  refine ⟨z*a i*y,mul_ne_zero (mul_ne_zero nz ni) ny,total,?_⟩
  intro k _ _ φ keep
  rw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at keep
  let M := vertexReductionMatrix F a i
  have ground : (M.map ι).mulVecLin.ker=E := by
    rw [show M=_ from rfl,vertexReductionMatrix_map,vertexReductionMatrix_kernel (hom.map ι) _ i
      (fun zero ↦ ni (RingOfIntegers.coe_injective zero))]
    exact congrArg (sectionVertexSpace f) ker
  have eq := integralKernel_reduction M E ground φ (minors k φ keep.1.1 i) (lattice k φ keep.2)
  rw [eq,show M=_ from rfl,vertexReductionMatrix_map,vertexReductionMatrix_kernel (hom.map φ) _ i keep.1.2,
    integralHyperplane_reductionSpan a i ker φ keep.1.2]

end DimensionGrowth
