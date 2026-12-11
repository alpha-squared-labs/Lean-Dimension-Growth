/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreKernelHeight
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreFreeRanks
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalClassCount
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSingular
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import all DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianWitness
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitRulingChart
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil

/-! The four-normal kernel is singular. Its quadratic polars are the
binary-by-binary matrices of free coordinates; every regular matrix
gives a Hessian of rank four in the original variables. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k K : Type} [Field k] [Field K] {n : ℕ}

/-- Free directions on a Segre presentation are singular and their
polars are explicit quadrics pulled back through the four normal rows.
Homogeneity of the residual follows from the actual cubic. -/
theorem segreKernel_freePolar [Infinite k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (L : Vec k n →ₗ[k] Vec k 4 × Vec k 4) (sur : Function.Surjective L) (G : Poly k 4)
    (values : ∀ x,eval x F=dot (L x).1 (segreFourValues (L x).2)+eval (L x).2 G)
    (v : Vec k n) (free : (L v).2=0) :
    v∈singularCone F ∧ polar F v=linearPullback ((LinearMap.snd k (Vec k 4) (Vec k 4)).comp L)
      (segreFreeQuadric (L v).1) := by
  obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have inv (z) : L (R z)=z := DFunLike.congr_fun right z
  let S := R.comp (LinearMap.inr k (Vec k 4) (Vec k 4))
  have eq : linearPullback S F=G := MvPolynomial.funext fun x ↦ by
    rw [eval_linearPullback,show S x=R (0,x) from rfl,values,inv]
    simp [dot]
  obtain ⟨N,tensor⟩ := segreNormalExists k
  let M : NormalForms k 4 4 := {N with residual := G, cubic := eq ▸ homogeneous_linearPullback S hom}
  have rep (x) : eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual :=
    (values x).trans (by rw [show M.mapValue (L x).2=_ from tensor _])
  refine ⟨M.singular_of_normalZero L rep v free,?_⟩
  rw [normalModel_freePolar M L rep v free]
  apply congrArg _
  apply MvPolynomial.funext
  intro x
  rw [segreFreeQuadric_eval,←tensor]
  simp [dot,M,NormalForms.mapValue,smul_eq_C_mul]

/-- A nonzero determinant of the coefficient matrix makes the
four-variable Segre quadric regular. -/
theorem segreFreeQuadric_effective_four [Infinite k] (a : Vec k 4) (nz : a 0*a 3-a 1*a 2≠0) :
    effective (segreFreeQuadric a)=4 := by
  let H := quadricHessian k 4 (segreFreeQuadric a)
  have entries : H=!![0,0,a 0,a 1;0,0,a 2,a 3;a 0,a 2,0,0;a 1,a 3,0,0] := by
    ext i j
    change eval 0 (pderiv j (pderiv i (segreFreeQuadric a)))=_
    fin_cases i <;> fin_cases j <;> simp [segreFreeQuadric,pderiv_X]
  have det : H.det=(a 0*a 3-a 1*a 2)^2 := by
    rw [entries,det_succ_row_zero]
    simp [det_fin_three,Fin.sum_univ_succ,submatrix,Fin.succAbove]
    ring
  rw [←quadricHessian_rank_effective (segreFreeQuadric_hom _)]
  exact H.rank_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det.trans_ne (pow_ne_zero _ nz))))

/-- A Hessian minor nonzero on the scalar extension of a rational
subspace is nonzero on a point of the subspace over the ground field. -/
theorem hessianRank_groundSubspaceWitness [Infinite K] (F : Poly K n)
    (D : Submodule K (Vec K n)) {r : ℕ} {x : Vec (Alg K) n} (hx : x∈baseSpace D)
    (rank : r≤(hessian (geometric F) x).rank) : ∃ h∈D,r≤(hessian F h).rank := by
  obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor _ _).mp rank
  by_contra! low
  apply minor
  rw [←hessianMinor_eval,geometric,←hessianMinor_map]
  apply baseSpace_vanishesOn D (hessianMinorPolynomial F a b) _ x hx
  intro y hy
  by_contra nonzero
  exact (low y hy).not_ge ((flagFrame_rank_iff_minor _ _).mpr
    ⟨a,b,(hessianMinor_eval F a b y).symm.trans_ne nonzero⟩)

theorem rationalSegreKernel_singular [CharZero K] {F : Poly K n} (hom : F.IsHomogeneous 3)
    {U : Submodule K (Vec K n)} (kernel : rationalSegreKernel F U) : (U : Set _)⊆singularCone F := by
  obtain ⟨L,G,sur,form,ker⟩ := kernel
  intro x hx
  let ι := algebraMap K (Alg K)
  have free := (ker _).mpr (Submodule.subset_span ⟨x,hx,rfl⟩)
  have singular := (segreKernel_freePolar (hom.map ι) L sur G form (extendVec ι x) free).1
  refine ⟨ι.injective ?_,fun i ↦ ι.injective ?_⟩
  · rw [map_zero,MvPolynomial.map_eval]
    exact singular.1
  · rw [map_zero,MvPolynomial.map_eval,←pderiv_map]
    exact singular.2 i

private theorem freePolar_rank [Infinite k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (L : Vec k n →ₗ[k] Vec k 4 × Vec k 4) (sur : Function.Surjective L) (G : Poly k 4)
    (values : ∀ x,eval x F=dot (L x).1 (segreFourValues (L x).2)+eval (L x).2 G)
    (v : Vec k n) (free : (L v).2=0) (det : (L v).1 0*(L v).1 3-(L v).1 1*(L v).1 2≠0) :
    (hessian F v).rank=4 := by
  let N := (LinearMap.snd k (Vec k 4) (Vec k 4)).comp L
  have onto : Function.Surjective N := fun x ↦ by
    obtain ⟨z,hz⟩ := sur (0,x)
    exact ⟨z,congrArg Prod.snd hz⟩
  rw [←show quadricHessian k n (polar F v)=hessian F v from cubicHessianMap_apply hom v,
    quadricHessian_rank_effective (cubicPolar_homogeneous hom v),
    (segreKernel_freePolar hom L sur G values v free).2]
  exact (surjectiveQuotient_effective N onto (fun z ↦ eval_linearPullback N z _)).trans (segreFreeQuadric_effective_four _ det)

/-- More than n−6 independent directions in the four-normal kernel
leave at least three independent free matrices after discarding the
kernel of the full eight-row presentation. -/
theorem rationalSegreKernel_largeDifference [CharZero K] {F : Poly K n} (hom : F.IsHomogeneous 3)
    {U : Submodule K (Vec K n)} (kernel : rationalSegreKernel F U)
    (D : Submodule K (Vec K n)) (sub : D≤U) (large : n<finrank K D+6) :
    ∃ h∈D,4≤(hessian F h).rank := by
  obtain ⟨L,G,sur,form,ker⟩ := kernel
  let k := Alg K
  let E := baseSpace D
  let A := ((LinearMap.fst k (Vec k 4) (Vec k 4)).comp L).comp E.subtype
  have inc : E≤baseSpace U := Submodule.span_mono (Set.image_mono sub)
  have bound : A.ker.map E.subtype≤L.ker := by
    rintro _ ⟨z,hz,rfl⟩
    exact Prod.ext (show (L z).1=0 from hz) ((ker _).mpr (inc z.property))
  have ld := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_prod,finrank_fin_fun,finrank_fin_fun] at ld
  have lost := Submodule.finrank_mono bound
  rw [Submodule.finrank_map_subtype_eq] at lost
  change finrank k A.ker≤finrank k L.ker at lost
  change 4+4+finrank k L.ker=n at ld
  have dimD := A.finrank_range_add_finrank_ker
  change finrank k A.range+finrank k A.ker=finrank k (baseSpace D) at dimD
  rw [baseSpace_finrank] at dimD
  obtain ⟨a,det⟩ := segreFreeOutput_exists_regular A.range (by omega)
  obtain ⟨z,hz⟩ := a.property
  apply hessianRank_groundSubspaceWitness F D z.property
  have free := (ker _).mpr (inc z.property)
  exact (freePolar_rank (hom.map _) L sur G form z free (by change A z 0*A z 3-A z 1*A z 2≠0; rw [hz]; exact det)).ge

/-- Count the original points whose actual differences in their own
kernel fibre span more than n−6 directions. -/
theorem rationalSegreKernel_largeClass_count (K : Type) [Field K] [NumberField K] (n : ℕ)
    (η : ℝ) (pos : 0<η) : ∃ C>(0:ℝ),∀ (F : Poly K n) (U : Submodule K (Vec K n)) (B : ℝ)
      (X : Set (Vec K n)),F.IsHomogeneous 3 → rationalSegreKernel F U → 2≤B → X⊆zeroBox F B →
      CardBound {p∈X | n<finrank K (originalDifferenceSpan {x∈X | U.mkQ x=U.mkQ p} p)+6}
        (C*B^((n:ℝ)-2+η)) := by
  obtain ⟨C,posC,count⟩ := regularPolarClass_count K n η pos
  refine ⟨C,posC,fun F U B X hom ker big box ↦ (count F U B X hom (rationalSegreKernel_singular hom ker) big box).subset ?_⟩
  rintro p ⟨hp,large⟩
  have inside : originalDifferenceSpan {x∈X | U.mkQ x=U.mkQ p} p≤U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero U).mp (show U.mkQ (x-p)=0 by rw [map_sub,hx.2,sub_self])
  obtain ⟨h,mem,rank⟩ := rationalSegreKernel_largeDifference hom ker _ inside large
  exact ⟨hp,h,mem,by omega⟩

end DimensionGrowth
