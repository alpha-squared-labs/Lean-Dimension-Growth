/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.FlatTangentHyperplanes
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.FlatTripleSections
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionPlanePoints
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! At every smooth rank-at-most-two point on a cubic, the quadratic
polar vanishes on the tangent hyperplane. In characteristic zero the
actual rational points therefore lie in the section vertices of a
uniformly finite family of ground-field hyperplanes. -/

public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

theorem hessianRank_fieldMap {E : Type} [Field E] (φ : k →+* E) (F : Poly k n) (x : Vec k n) :
    (hessian (map φ F) (φ ∘ x)).rank = (hessian F x).rank := by
  have eq : hessian (map φ F) (φ ∘ x) = (hessian F x).map φ := by
    ext i j
    exact hessianSamples_map φ F x i j
  rw [eq]
  let M := hessian F x
  apply eq_of_forall_le_iff
  intro r
  rw [flagFrame_rank_iff_minor,flagFrame_rank_iff_minor]
  apply exists_congr
  intro p
  apply exists_congr
  intro q
  change ((M.submatrix p q).map φ).det≠0 ↔ (M.submatrix p q).det≠0
  have det : φ (M.submatrix p q).det=((M.submatrix p q).map φ).det := φ.map_det _
  rw [←det,map_ne_zero]

/-- On the tangent hyperplane, the smooth point is in the radical of
the restricted Hessian. If its polar were nonzero there, the rank-two
radical lemma would put it in the full kernel, killing its gradient. -/
theorem rankTwo_tangentVertex [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (p : Vec k n) (onF : eval p F=0) (smooth : gradientAt F p≠0)
    (low : (hessian F p).rank≤2) :
    p ∈ sectionVertex F (dotProductEquiv k (Fin n) (gradientAt F p)).ker := by
  let H := (dotProductEquiv k (Fin n) (gradientAt F p)).ker
  have tangent (v : Vec k n) : v∈H ↔ v ⬝ᵥ gradientAt F p=0 := by
    change gradientAt F p ⬝ᵥ v=0 ↔ _
    rw [dotProduct_comm]
  have inside : p∈H := (tangent p).mpr (by
    simpa only [dotProduct,gradientAt,map_sum,map_mul,eval_X,map_nsmul,onF,nsmul_zero] using
      congrArg (eval p) hom.sum_X_mul_pderiv)
  have rad := (mem_restrictedMatrixRadical (hessian F p) H p).mpr ⟨inside,by
    intro v hv
    change v ⬝ᵥ (hessian F p) *ᵥ p=0
    rw [cubicHessian_mul_self hom,dotProduct_smul,(tangent v).mp hv,smul_zero]⟩
  by_contra out
  have zero : (hessian F p) *ᵥ p=0 := lowHessian_sectionRadical hom inside out low rad
  rw [cubicHessian_mul_self hom,smul_eq_zero] at zero
  exact smooth (zero.resolve_left (by norm_num))

/-- A bounded list of K-hyperplanes suffices, even when individual
geometric components of the rank-two locus have a larger definition field. -/
theorem rankTwo_rationalTangentFlags (n : ℕ) (fit : 2≤n) :
    ∃ d : ℕ, ∀ (K : Type) [Field K] [CharZero K] (F : Poly K n), geoForm 3 F →
      ∃ planes : Finset (Submodule K (Vec K n)), planes.card≤d ∧
        (∀ H∈planes,finrank K H+1=n) ∧ ∀ p : Vec K n, eval p F=0 → gradientAt F p≠0 →
          (hessian F p).rank≤2 → ∃ H∈planes,p∈sectionVertexSpace F H := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  obtain ⟨d,flat⟩ := flatCubic_tangentHyperplanes m
  refine ⟨d,?_⟩
  intro K _ _ F geo
  let φ := algebraMap K (Alg K)
  let G := geometric F
  have hom : G.IsHomogeneous 3 := geo.1.map _
  obtain ⟨cuts,size,_,covers⟩ := flat (Alg K) G hom geo.2
  let H (l : Dual (Alg K) (Vec (Alg K) (m+2))) := rationalPart l.ker
  let planes := (cuts.image H).filter (fun V : Submodule K (Vec K (m+2)) ↦ finrank K V+1=m+2)
  refine ⟨planes,(Finset.card_filter_le ..).trans (Finset.card_image_le.trans size),
    fun V hv ↦ (Finset.mem_filter.mp hv).2,?_⟩
  intro p onF smooth low
  let q := φ ∘ p
  have grad : gradientAt G q=φ ∘ gradientAt F p := by
    funext i
    change eval (φ ∘ p) (pderiv i (map φ F))=φ (eval p (pderiv i F))
    rw [pderiv_map,←map_eval]
  have sg : gradientAt G q≠0 := by
    intro zero
    apply smooth
    funext i
    exact φ.injective ((congrFun (grad.symm.trans zero) i).trans (map_zero φ).symm)
  have nq : q≠0 := by
    intro z
    apply sg
    rw [z]
    simpa using cubicGradient_smul hom 0 (0 : Vec (Alg K) (m+2))
  have onG : eval q G=0 := (map_eval φ p F).symm.trans (by rw [onF,map_zero])
  have rank : (hessian G q).rank≤2 := (hessianRank_fieldMap φ F p).le.trans low
  have ev := rankTwo_tangentVertex hom q onG sg rank
  obtain ⟨l,mem,test⟩ := covers q nq onG sg fun v hv ↦ ev.2 v
    (show gradientAt G q ⬝ᵥ v=0 from (dotProduct_comm ..).trans hv)
  let t := dotProductEquiv K (Fin (m+2)) (gradientAt F p)
  have eq : H l=t.ker := by
    ext v
    change l (extendVec φ v)=0 ↔ gradientAt F p ⬝ᵥ v=0
    rw [←test,grad]
    change (∑ i,φ (v i)*φ (gradientAt F p i))=0 ↔ _
    simp only [←map_mul,←map_sum,map_eq_zero_iff _ φ.injective]
    exact Iff.of_eq (congrArg (·=0) (dotProduct_comm v (gradientAt F p)))
  have height := Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr smooth)
  rw [finrank_fin_fun] at height
  refine ⟨H l,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ mem,by rw [eq]; exact height⟩,?_⟩
  rw [eq]
  exact rankTwo_tangentVertex geo.1 p onF smooth low

end DimensionGrowth
