/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixQuaternaryLineCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TernaryPolarPencil
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourier
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The opposite-scalar displacement with zero normal coordinate in
the base-line case of `Claim.descendedSingularPlane`. A pure mixed form with invertible cross block
descends through any one-dimensional output kernel. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Every hyperplane of two-by-two matrices contains an invertible matrix.
The corresponding quaternary quadratic has zero pure binary terms. -/
private theorem pureMixed_annihilator (t : Vec k 7) :
    ∃ w : Vec k 7, dot w t=0 ∧ w 0=0 ∧ w 1=0 ∧ w 2=0 ∧ w 3*w 6-w 4*w 5≠0 := by
  by_cases a : t 3=0
  · by_cases d : t 6=0
    · refine ⟨![0,0,0,1,0,0,1],?_,rfl,rfl,rfl,by norm_num⟩
      simp [dot,Fin.sum_univ_succ,a,d]
    · refine ⟨![0,0,0,0,1,1,-(t 4+t 5)/t 6],?_,rfl,rfl,rfl,by norm_num⟩
      simp [dot,Fin.sum_univ_succ,d]
  · refine ⟨![0,0,0,-(t 4+t 5)/t 3,1,1,0],?_,rfl,rfl,rfl,by norm_num⟩
    simp [dot,Fin.sum_univ_succ,a]

/-- Six independent outputs from the seven quadrics through the base line
contain a pure mixed member with nonzero mixed determinant, even over the
ground field of the presentation. -/
theorem baseLineQuotient_nonsingularMixed (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1) :
    ∃ c : Vec k 6, let w := quotientFourierFrequency A c
      w 0=0 ∧ w 1=0 ∧ w 2=0 ∧ w 3*w 6-w 4*w 5≠0 := by
  obtain ⟨v,_,all⟩ := finrank_eq_one_iff'.mp one
  obtain ⟨w,kill,rest⟩ := pureMixed_annihilator (v:Vec k 7)
  let D := dotProductEquiv k (Fin 7)
  have member : D w∈A.dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro x hx
    obtain ⟨a,ha⟩ := all ⟨x,hx⟩
    have eq : a • (v : Vec k 7)=x := congrArg Subtype.val ha
    change w ⬝ᵥ x=0
    rw [←eq,dotProduct_smul,show w ⬝ᵥ (v:Vec k 7)=0 from kill,smul_zero]
  obtain ⟨g,hg⟩ := member
  let c := (dotProductEquiv k (Fin 6)).symm g
  have pull : quotientFourierFrequency A c=w := by
    apply D.injective
    apply LinearMap.ext
    intro x
    change dot (quotientFourierFrequency A c) x=dot w x
    rw [quotientFourierFrequency_dot]
    exact (DFunLike.congr_fun ((dotProductEquiv k (Fin 6)).apply_symm_apply g) (A x)).trans
      (DFunLike.congr_fun hg x)
  exact ⟨c,pull ▸ rest⟩

/-- The two-by-two mixed determinant as a polynomial in the six original
coefficient displacements. -/
def baseLineMixedDiscriminant (A : Vec k 7 →ₗ[k] Vec k 6) : Poly k 6 :=
  let L (j : Fin 7) := functionalPolynomial ((LinearMap.proj j).comp (quotientFourierFrequency A))
  L 3*L 6-L 4*L 5

theorem baseLineMixedDiscriminant_eval (A : Vec k 7 →ₗ[k] Vec k 6) (c : Vec k 6) :
    let w := quotientFourierFrequency A c
    eval c (baseLineMixedDiscriminant A)=w 3*w 6-w 4*w 5 := by
  simp [baseLineMixedDiscriminant,eval_functionalPolynomial]

theorem baseLineMixedDiscriminant_nonzero (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1) :
    baseLineMixedDiscriminant A≠0 ∧ (baseLineMixedDiscriminant A).IsHomogeneous 2 := by
  obtain ⟨c,_,_,_,nz⟩ := baseLineQuotient_nonsingularMixed A one
  refine ⟨fun zero ↦ nz ((baseLineMixedDiscriminant_eval A c).symm.trans (zero ▸ map_zero _)),?_⟩
  exact ((functionalPolynomial_hom _).mul (functionalPolynomial_hom _)).sub
    ((functionalPolynomial_hom _).mul (functionalPolynomial_hom _))

private def baseLineQuadricEquation (w : Vec k 7) : Poly k 4 :=
  C (w 0)*X 0^2+C (w 1)*(X 0*X 1)+C (w 2)*X 1^2+
  C (w 3)*(X 0*X 2)+C (w 4)*(X 0*X 3)+C (w 5)*(X 1*X 2)+C (w 6)*(X 1*X 3)

private theorem baseLineQuadricEquation_eval (w : Vec k 7) (x : Vec k 4) :
    eval x (baseLineQuadricEquation w)=dot w (baseLineQuadraticValue x) := by
  simp [baseLineQuadricEquation,baseLineQuadraticValue,dot,Fin.sum_univ_succ]
  ring

private def baseLinePolarMatrix (w : Vec k 7) : Mat k 4 :=
  !![2*w 0,w 1,w 3,w 4;w 1,2*w 2,w 5,w 6;w 3,w 5,0,0;w 4,w 6,0,0]

private theorem baseLineQuadricEquation_hessian (w : Vec k 7) :
    quadricHessian k 4 (baseLineQuadricEquation w)=baseLinePolarMatrix w := by
  ext i j
  change eval 0 (pderiv j (pderiv i (baseLineQuadricEquation w)))=_
  fin_cases i <;> fin_cases j <;>
    simp [baseLineQuadricEquation,baseLinePolarMatrix,pderiv_X,map_ofNat] <;> ring

private theorem baseLinePolarMatrix_det (w : Vec k 7) :
    (baseLinePolarMatrix w).det=(w 3*w 6-w 4*w 5)^2 := by
  rw [det_succ_row_zero]
  simp [baseLinePolarMatrix,det_fin_three,Fin.sum_univ_succ,Matrix.submatrix,Fin.succAbove]
  ring

/-- The Hessian determinant of the actual normal quadratic equals the
square of the mixed minor, independently of all pure binary terms. -/
theorem baseLineQuotient_hessianDiscriminant [Infinite k] (A : Vec k 7 →ₗ[k] Vec k 6)
    (c : Vec k 6) (Q : Poly k 4) (value : ∀ x,eval x Q=dot c (A (baseLineQuadraticValue x))) :
    (quadricHessian k 4 Q).det=(eval c (baseLineMixedDiscriminant A))^2 := by
  let w := quotientFourierFrequency A c
  have eq : Q=baseLineQuadricEquation w := MvPolynomial.funext fun x ↦ (value x).trans
    ((quotientFourierFrequency_dot A c (baseLineQuadraticValue x)).symm.trans (baseLineQuadricEquation_eval w x).symm)
  rw [eq,baseLineQuadricEquation_hessian,baseLinePolarMatrix_det,baseLineMixedDiscriminant_eval]

/-- With the normal displacement fixed at zero, the six-dimensional
coefficient block loses at least one further dimension at rank below four. -/
theorem baseLineQuotient_lowHessianDimension [IsAlgClosed k] (A : Vec k 7 →ₗ[k] Vec k 6)
    (one : finrank k A.ker=1) (Q : Vec k 6 → Poly k 4)
    (value : ∀ c x,eval x (Q c)=dot c (A (baseLineQuadraticValue x))) :
    dimAtMost {c : Vec k 6 | (quadricHessian k 4 (Q c)).rank<4} 5 := by
  apply dimAtMost_subset (T:={c | eval c (baseLineMixedDiscriminant A)=0}) _ (hypersurface_dimAtMost
    (baseLineMixedDiscriminant_nonzero A one).1)
  intro c low
  by_contra nz
  have det : (quadricHessian k 4 (Q c)).det≠0 :=
    (baseLineQuotient_hessianDiscriminant A c (Q c) (value c)) ▸ pow_ne_zero 2 nz
  have rk := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det))
  exact (Nat.ne_of_lt low) (by simpa using rk)

/-- On the original ten-dimensional displacement space, the zero normal
displacement and Hessian rank at most three impose at least five
independent conditions, uniformly in the adapted frame. -/
theorem baseLineQuotient_zeroNormalRank_codim [IsAlgClosed k] (A : Vec k 7 →ₗ[k] Vec k 6)
    (one : finrank k A.ker=1) (M : NormalForms k 4 6)
    (output : ∀ x,M.mapValue x=A (baseLineQuadraticValue x))
    (F : Poly k 10) (hom : F.IsHomogeneous 3) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual) :
    codimAtLeast {h : Vec k 10 | (e h).2=0 ∧ (hessian F h).rank≤3} 5 := by
  let Q (c : Vec k 6) := ∑ i,c i • M.outputs i
  have quad (c) : (Q c).IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ by rw [smul_eq_C_mul];exact (M.quadratic i).C_mul _
  have val (c x) : eval x (Q c)=dot c (A (baseLineQuadraticValue x)) := by
    rw [←output]
    simp [Q,dot,NormalForms.mapValue,smul_eq_C_mul]
  let S := {c : Vec k 6 | (quadricHessian k 4 (Q c)).rank<4}
  let T := {h : Vec k 10 | (e h).2=0 ∧ (hessian F h).rank≤3}
  let N := (LinearMap.snd k (Vec k 6) (Vec k 4)).comp e.toLinearMap
  let C := (LinearMap.fst k (Vec k 6) (Vec k 4)).comp e.toLinearMap
  let R := e.symm.toLinearMap.comp (LinearMap.inr k (Vec k 6) (Vec k 4))
  let J := e.symm.toLinearMap.comp (LinearMap.inl k (Vec k 6) (Vec k 4))
  have step (h) (hn : (e h).2=0) : (quadricHessian k 4 (Q (C h))).rank≤(hessian F h).rank := by
    have polarEq : polar F h=linearPullback N (Q (C h)) := normalModel_freePolar M e.toLinearMap form h hn
    have backEq : linearPullback R (polar F h)=Q (C h) := by
      apply MvPolynomial.funext
      intro x
      rw [eval_linearPullback,polarEq,eval_linearPullback]
      change eval (e (e.symm (0,x))).2 _=_
      rw [e.apply_symm_apply]
    have eq : quadricHessian k 10 (polar F h)=hessian F h := cubicHessianMap_apply hom h
    rw [quadricHessian_rank_effective (quad _),←eq,quadricHessian_rank_effective (cubicPolar_homogeneous hom h),←backEq]
    exact effective_pullback_le_effective R (polar F h)
  have dim := linearImage_dimension_le S T C J (fun h hT ↦ (step h hT.1).trans_lt
    (Nat.lt_succ_of_le hT.2)) (fun h hT ↦ by
      change e.symm ((e h).1,0)=h
      rw [←show (e h).2=0 from hT.1,Prod.mk.eta,e.symm_apply_apply])
  exact Or.inr ⟨by decide,dim.trans (affineDim_le_of_dimAtMost (baseLineQuotient_lowHessianDimension A one Q val))⟩

end DimensionGrowth
