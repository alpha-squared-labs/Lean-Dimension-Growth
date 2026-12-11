/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicSingularDivisor
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Away from the second normal coordinate the original cubic is the
graph of the rational coordinate supplied by its scroll matrix. Its
ambient coordinates are separated by the projection and that entry. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {m n : ℕ}

/-- Evaluation of a homogeneous form of degree one is a linear map. -/
@[expose] def linearFormEvaluation {F : Poly k n} (h : F.IsHomogeneous 1) : Dual k (Vec k n) where
  toFun x := eval x F
  map_add' x y := by obtain ⟨v,rfl⟩ := homogeneous_one h; simp [linForm,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by simpa using h.eval_smul c x

/-- An independent linear entry together with a projection of
corank one separates all ambient vectors. -/
theorem projection_extraEntry_injective [Infinite k] (L : Vec k n →ₗ[k] Vec k m)
    (onto : Function.Surjective L) (size : n=m+1) (I : Ideal (Poly k n))
    {W : Poly k n} (linear : W.IsHomogeneous 1)
    (ind : ∀ G : Poly k m, G.IsHomogeneous 1 → W-linearPullback L G∉I) :
    Function.Injective (fun x ↦ (L x,eval x W)) := by
  let w := linearFormEvaluation linear
  obtain ⟨J,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (y) : L (J y)=y := DFunLike.congr_fun right y
  obtain ⟨z,kernel,nz⟩ : ∃ z : Vec k n,L z=0 ∧ w z≠0 := by
    by_contra! all
    let g := functionalPolynomial (w.comp J)
    apply ind g (functionalPolynomial_hom _)
    have eq : W=linearPullback L g := by
      apply MvPolynomial.funext
      intro x
      rw [eval_linearPullback,eval_functionalPolynomial]
      have same := all (x-J (L x)) (by rw [map_sub,split,sub_self])
      exact sub_eq_zero.mp (w.map_sub x _ ▸ same)
    rw [eq,sub_self]; exact I.zero_mem
  let A := L.prod w
  have surj : Function.Surjective A := by
    rintro ⟨y,b⟩
    let x := J y
    let c := (b-w x)/w z
    refine ⟨x+c • z,Prod.ext ?_ ?_⟩
    · change L (x+c • z)=y
      rw [map_add,map_smul,kernel,smul_zero,add_zero,split]
    · change w (x+c • z)=b
      rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,add_sub_cancel]
  have ranks : finrank k (Vec k n)=finrank k (Vec k m × k) := by
    simpa only [finrank_prod,finrank_fin_fun,finrank_self] using size
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ranks).mpr surj

/-- Every point of the graph on the stated principal open belongs to
the source, in its original embedding. -/
theorem cubicProjection_matrixOpen [Infinite k] (I : Ideal (Poly k n)) (L : Vec k n →ₗ[k] Vec k m)
    (onto : Function.Surjective L) (size : n=m+1) {F : Poly k m}
    (image : L '' zeroLocus k I={y | eval y F=0}) (T : CubicProjectionScrollMatrix I (linearPullback L) F)
    (x : Vec k n) (openChart : eval (L x) T.v≠0) :
    x∈zeroLocus k I ↔ eval (L x) F=0 ∧ eval (L x) T.u*eval (L x) T.a=eval (L x) T.v*eval x T.w := by
  have rel (y) (hy : y∈zeroLocus k I) :
      eval (L y) T.u*eval (L y) T.a=eval (L y) T.v*eval y T.w := by
    have van := hy _ T.minor₀₁
    change eval y (linearPullback L T.u*linearPullback L T.a-linearPullback L T.v*T.w)=0 at van
    simpa only [map_sub,map_mul,eval_linearPullback,sub_eq_zero] using van
  refine ⟨fun h ↦ ⟨(Set.ext_iff.mp image _).mp ⟨x,h,rfl⟩,rel x h⟩,?_⟩
  rintro ⟨van,graph⟩
  obtain ⟨y,hy,same⟩ := (Set.ext_iff.mp image _).mpr van
  have atY := rel y hy
  rw [same] at atY
  have eq := projection_extraEntry_injective L onto size I T.linearW T.independent
    (Prod.ext same (mul_left_cancel₀ openChart (atY.symm.trans graph)))
  exact eq ▸ hy

end DimensionGrowth
