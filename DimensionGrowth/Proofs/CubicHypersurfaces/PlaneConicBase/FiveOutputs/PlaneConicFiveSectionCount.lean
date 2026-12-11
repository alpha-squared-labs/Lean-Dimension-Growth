/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveFreeDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.IndependentInvariantDirections
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.DimensionGrowthOfShortFreeCubics
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.SmallSectionVertexProjective

/-! The intrinsic hyperplane and its full section vertex give an
original-field height test also for singular plane conics. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The ground points of the span of the geometric Hessian rank-six
locus. In a five-output plane-conic model this span is a hyperplane. -/
@[expose] def planeConicHessianHyperplane {K : Type} [Field K] {n : ℕ} (F : Poly K n) : Submodule K (Vec K n) :=
  planeFieldPoints K (Submodule.span (Alg K) {x | (hessian (geometric F) x).rank≤6})

theorem planeConicHessianHyperplane_eq {K : Type} [Field K] {n : ℕ} {F : Poly K n}
    {H : Submodule K (Vec K n)} (low : ∀ x∈baseSpace H,(hessian (geometric F) x).rank≤6)
    (high : ∀ x,x∉baseSpace H → (hessian (geometric F) x).rank=8) : planeConicHessianHyperplane F=H := by
  have locus : {x | (hessian (geometric F) x).rank≤6}=(baseSpace H : Set _) := by
    ext x
    refine ⟨fun hx ↦ ?_,low x⟩
    by_contra off
    have cap : (hessian (geometric F) x).rank≤6 := hx
    rw [high x off] at cap
    omega
  rw [planeConicHessianHyperplane,locus,Submodule.span_eq]
  exact planeFieldPoints_extension H

/-- For every rank of the marked conic, the original section vertex has
codimension at most five in the original vector space. -/
theorem planeConicFive_largeGroundSection {K : Type} [Field K] [CharZero K] {n r : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (shape : geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic r) :
    let H := planeConicHessianHyperplane F
    finrank K H+1=n ∧ n≤finrank K (sectionVertexSpace F H)+5 := by
  obtain ⟨M,model,conic⟩ := shape
  obtain ⟨A,G,sym,_,_,L,sur,form⟩ := planeConicFive_presentation _ M model conic
  obtain ⟨H,dim,cut,low,high⟩ := planeConicFive_groundHyperplane F hom ⟨M,model,conic⟩ A G L sur form
  let k := Alg K
  let N := (LinearMap.snd k (Vec k 5) (Vec k 4)).comp L
  let C := (LinearMap.proj 0 : Vec k 5 →ₗ[k] k).comp ((LinearMap.fst k _ _).comp L)
  let P := C.vecCons N
  have inc : P.ker≤baseSpace (sectionVertexSpace F H) := by
    intro v hv
    have norm : (L v).2=0 := funext fun j ↦ congrFun (show P v=0 from hv) j.succ
    have co : (L v).1 0=0 := congrFun (show P v=0 from hv) 0
    rw [sectionVertex_baseChange F hom,planeConicFive_sectionVertex_iff _ A sym G L sur form (baseSpace H)
      (by rwa [baseSpace_finrank]) cut]
    refine ⟨(cut _).mpr (congrFun norm 0),?_,?_⟩
    · rw [norm,show Fin.tail (0 : Vec k 4)=0 from rfl,mulVec_zero]
    · simp [norm,co,show Fin.tail (0 : Vec k 4)=0 from rfl]
  have lower := Submodule.finrank_mono inc
  rw [baseSpace_finrank] at lower
  have sz := P.finrank_range_add_finrank_ker
  have cap : finrank k P.range≤5 := P.range.finrank_le.trans_eq (finrank_fin_fun k)
  rw [finrank_fin_fun] at sz
  change finrank (Alg K) P.range≤5 at cap
  dsimp only
  rw [planeConicHessianHyperplane_eq low high]
  exact ⟨dim,by omega⟩

/-- In the smooth-conic case the distinguished original hyperplane and
its vertex recover the complete geometric free space. -/
theorem planeConicFive_rankThree_canonicalFree {K : Type} [Field K] [CharZero K] {n : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (shape : geomNormal F 4 5 fun M ↦ M.vanishesOnPlaneConic 3) :
    let H := planeConicHessianHyperplane F
    rationalPlaneConicFiveFree F (sectionVertexSpace F H) ∧ finrank K (sectionVertexSpace F H)+5=n := by
  obtain ⟨M,model,conic⟩ := shape
  obtain ⟨A,G,sym,full,_,L,sur,form⟩ := planeConicFive_presentation _ M model conic
  obtain ⟨H,_,cut,low,high⟩ := planeConicFive_groundHyperplane F hom ⟨M,model,conic⟩ A G L sur form
  obtain ⟨H',_,cut',ker⟩ := planeConicFive_freeDescent_of_noRadicalTranslation F hom ⟨M,model,conic⟩ A sym G L sur form
    (planeConicNoRadicalTranslation_of_rank A sym full G)
  have same : baseSpace H'=baseSpace H := Submodule.ext fun x ↦ (cut' x).trans (cut x).symm
  have eq : H'=H := by
    have eq := congrArg (planeFieldPoints K) same
    rwa [show planeFieldPoints K (baseSpace H')=H' from planeFieldPoints_extension H',
      show planeFieldPoints K (baseSpace H)=H from planeFieldPoints_extension H] at eq
  subst H'
  have member : rationalPlaneConicFiveFree F (sectionVertexSpace F H) := ⟨A,G,L,sur,form,ker⟩
  dsimp only
  rw [planeConicHessianHyperplane_eq low high]
  exact ⟨member,(planeConicFive_freeInvariant F _ member).1⟩

/-- All ranks are covered under the Plücker-height condition on the
actual original section vertex, with no descent hypothesis on any
presentation space and at arbitrary coefficient height. -/
theorem planeConicFive_canonicalSection_shortFree (K : Type) [Field K] [NumberField K]
    (n : ℕ) (large : 9≤n) (D : ℝ) (one : 1≤D) : ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦
      let V := sectionVertexSpace F (planeConicHessianHyperplane F)
      geomNormal F 4 5 (fun P ↦ P.vanishesOnPlaneConic 1) ∧
        planeHeight V≤D*B^((finrank K V:ℝ)/3) ∧ shortFree F (M*B)) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨M,unit,count⟩ := smallInvariantSection_projective invariantVertexSmallHeight_proved K n D one
  refine ⟨M,unit,((strongCoefficientCutoff_proved K n).union ((nonnormalOrPlaneCubicBase_proved K n).union count)).monoFamily ?_⟩
  rintro F B geo ⟨shape,budget,free⟩
  by_cases high : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,high⟩
  by_cases singular : singularCodim F 1
  · exact Or.inr (Or.inl ⟨by omega,Or.inl singular⟩)
  obtain ⟨width,dim⟩ := planeConicFive_largeGroundSection F geo.1 shape
  let H := planeConicHessianHyperplane F
  exact Or.inr (Or.inr ⟨singular,le_of_not_ge high,free,H,sectionVertexSpace F H,
    sectionVertex_invariant F H width,by dsimp [H];omega,budget⟩)

/-- In ten original coordinates no restriction on the original vertex
line is needed for the canonical section-height estimate. -/
theorem planeConicFive_ten_canonicalHeight (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] (D : ℝ) (one : 1≤D) : withEpsilon K 10 (fun F B ↦
      let V := sectionVertexSpace F (planeConicHessianHyperplane F)
      geomNormal F 4 5 (fun P ↦ P.vanishesOnPlaneConic 1) ∧ planeHeight V≤D*B^((finrank K V:ℝ)/3)) := by
  obtain ⟨M,unit,count⟩ := planeConicFive_canonicalSection_shortFree K 10 (by decide) D one
  have base : withEpsilon K 9 (fun _ _ ↦ True) := fun ε pos ↦ cubicEstimate_of_variety (d:=7) (seven K 8 ε pos)
  have short := cubicCount_of_shortVertexLine 9 (by decide) base M (zero_lt_one.trans_le unit)
  apply (short.union count).monoFamily
  rintro F B geo ⟨shape,height⟩
  by_cases free : shortFree F (M*B)
  · exact Or.inr ⟨shape,height,free⟩
  · exact Or.inl free

end DimensionGrowth
