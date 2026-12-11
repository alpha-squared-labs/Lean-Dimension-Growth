/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.TwoNormalPencil
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceGeometry
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernarySectionOpen

/-! In sixteen affine coordinates the two-row frames giving abnormal
six-dimensional vector sections of an eight-variable cubic lie in
codimension at least four. Projection away from a four-dimensional
linear space proves the dimension bound for explicit closed equations. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Projection along a vector subspace disjoint from the nonzero homogeneous locus bounds its dimension. -/
theorem homogeneousEquations_dimension {k : Type} [Field k] [IsAlgClosed k] {n r h d : ℕ}
    (P : Fin h → Poly k n) (hom : ∀ i, (P i).IsHomogeneous d)
    (L : Vec k r →ₗ[k] Vec k n) (inj : Function.Injective L)
    (avoid : ∀ t ≠ 0, ∃ i, eval (L t) (P i) ≠ 0) :
    dimAtMost {x : Vec k n | ∀ i, eval x (P i) = 0} (n-r:ℕ) := by
  let I := Ideal.span (Set.range P)
  have locus : zeroLocus k I = {x | ∀ i, eval x (P i) = 0} := by
    rw [show I = Ideal.span _ from rfl,zeroLocus_span]
    ext x
    exact Set.forall_mem_range
  let U := LinearMap.range L
  have rank : finrank k U = r := (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k)
  have dim := U.finrank_quotient_add_finrank
  rw [rank,finrank_fin_fun] at dim
  let b := finBasisOfFinrankEq k (Vec k n ⧸ U) (show finrank k (Vec k n ⧸ U) = n-r by omega)
  let q := b.equivFun.toLinearMap.comp U.mkQ
  let forms (i : Fin (n-r)) := linForm (q.toMatrix' i)
  rw [← locus]
  apply dimAtMost_of_affineDim_le
  apply homogeneousLocus_dimension_of_projection I _ forms (fun _ ↦
    (homogeneousSubmodule (Fin n) k 1).sum_mem fun _ _ ↦ (isHomogeneous_X k _).C_mul _)
  · intro x hx van
    have zero : q x = 0 := by
      rw [← q.toMatrix'_mulVec x]; funext i
      simpa [forms,linForm,mulVec,dotProduct] using van i
    obtain ⟨t,rfl⟩ : x ∈ U := (Submodule.Quotient.mk_eq_zero U).mp (b.equivFun.map_eq_zero_iff.mp zero)
    by_contra nz
    obtain ⟨i,hit⟩ := avoid t (fun z ↦ nz (z ▸ map_zero L))
    exact hit (hx _ (Ideal.subset_span (Set.mem_range_self i)))
  · apply Ideal.homogeneous_span
    rintro _ ⟨i,rfl⟩
    exact ⟨d,hom i⟩

/-- The bounded closed locus contains every pair whose common kernel
lacks a smooth ternary section. No rank assumption on the two rows is
needed for this containment. -/
theorem abnormalTwoNormal_frameCover :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k 8),
      F.IsHomogeneous 3 → F ≠ 0 → dimAtMost (singularCone F) 5 →
      ∃ Z : Set (Vec k 16), complexity Z b ∧ dimAtMost Z 12 ∧ ∀ z ∉ Z,
        ∃ T : Vec k 3 →ₗ[k] Vec k 8, (∀ i, LinearMap.range T ≤ (normalPairRow z i).ker) ∧
          ∀ u ∈ singularCone (linearPullback T F), u = 0 := by
  obtain ⟨D,certificate⟩ := ternarySection_certificate 8 (by decide)
  refine ⟨16+(4+D*2)+1,?_⟩
  intro k _ _ _ F hom nz small
  obtain ⟨P,np,degree,test⟩ := certificate k F hom nz small
  obtain ⟨v,hv⟩ := boundedPolynomialValue P np le_rfl
  let A (i : Fin 3) (j : Fin 8) : k := (v (finProdFinEquiv (i,j))).val
  have hit : eval (ternaryFrameEntries A) P ≠ 0 := by
    have eq : ternaryFrameEntries A = fun i ↦ ((v i).val:k) := by
      funext i; simp only [ternaryFrameEntries,A,Prod.mk.eta,Equiv.apply_symm_apply]
    rwa [eq]
  have smooth := test A hit
  rw [restricted_eq_linearPullback] at smooth
  let U := LinearMap.range (ternaryFrameMap A)
  have rank : finrank k U = 3 :=
    (LinearMap.finrank_range_of_inj (smoothTernaryFrame_injective hom _ smooth)).trans (finrank_fin_fun k)
  have dim := U.finrank_quotient_add_finrank
  rw [rank,finrank_fin_fun] at dim
  change finrank k (Vec k 8 ⧸ U)+3 = 8 at dim
  let base := finBasisOfFinrankEq k (Vec k 8 ⧸ U) (show finrank k (Vec k 8 ⧸ U) = 5 by omega)
  let q := base.equivFun.toLinearMap.comp U.mkQ
  have sur : Function.Surjective q := base.equivFun.surjective.comp (LinearMap.range_eq_top.mp U.range_mkQ)
  choose e lift using fun j : Fin 5 ↦ sur (Pi.single j 1)
  let Q (i : Fin 4) := pairTernaryTest P A (e i.castSucc) (e i.succ)
  let Z := {z : Vec k 16 | ∀ i, eval z (Q i) = 0}
  have homQ (i) : (Q i).IsHomogeneous (2+P.totalDegree*2) := pairTernaryTest_homogeneous ..
  have vanish (j) : q (A j) = 0 := by
    have col : A j ∈ U := ⟨Pi.single j 1,by
      funext l; simp [ternaryFrameMap,mulVec,dotProduct,Pi.single_apply,mul_ite]⟩
    change base.equivFun (U.mkQ (A j)) = 0
    exact base.equivFun.map_eq_zero_iff.mpr ((Submodule.Quotient.mk_eq_zero U).mpr col)
  refine ⟨Z,?_,homogeneousEquations_dimension Q homQ (twoNormalPencil q) (twoNormalPencil_injective q e lift) ?_,?_⟩
  · let chart : Chart k 16 := ⟨List.ofFn Q,[]⟩
    have eq : Z = chart.carrier := by
      ext z
      simp only [Z,chart,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_ofFn_iff,List.not_mem_nil,
        false_implies,implies_true,and_true]
    rw [eq]
    apply Chart.complexity_carrier
    refine ⟨by simp [chart],?_⟩
    intro f hf
    obtain ⟨i,rfl⟩ : ∃ i, Q i = f := List.mem_ofFn.mp (by simpa only [chart,List.append_nil] using hf)
    exact (homQ i).totalDegree_le.trans (by omega)
  · intro t nt
    obtain ⟨i,good⟩ := twoNormalPencil_nonzeroMinor q e lift t nt
    exact ⟨i,pairTernaryTest_nonzero_of_fixed P A hit _ _ _ good (fun a j ↦ by
      rw [twoNormalPencil_row,vanish,dotProduct_zero])⟩
  · intro z out
    obtain ⟨i,hi⟩ : ∃ i, eval z (Q i) ≠ 0 := by simpa [Z] using out
    exact pairTernaryTest_smooth F P test A _ _ z hi

end DimensionGrowth
