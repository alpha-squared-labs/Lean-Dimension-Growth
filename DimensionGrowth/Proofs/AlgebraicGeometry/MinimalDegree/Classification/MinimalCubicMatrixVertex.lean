/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicMatrixGraph
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.CubicScrollProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.TernaryConic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Nullstellensatz

/-! The six ambient linear forms needed for the graph are the
two normal coordinates, the three coefficients of the cubic and its
extra integral coordinate. Their common kernel acts on the entire
original cone, including the boundary of the graph. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {m n d : ℕ}

/-- The six linear forms controlling the cubic and its graph. -/
@[expose] def CubicProjectionScrollMatrix.coordinateMap {I : Ideal (Poly k n)} {F : Poly k m}
    (L : Vec k n →ₗ[k] Vec k m) (T : CubicProjectionScrollMatrix I (linearPullback L) F) :
    Vec k n →ₗ[k] Vec k 6 := LinearMap.pi ![(linearFormEvaluation T.linearU).comp L,
      (linearFormEvaluation T.linearV).comp L,(linearFormEvaluation T.linearA).comp L,
      (linearFormEvaluation T.linearB).comp L,(linearFormEvaluation T.linearC).comp L,
      linearFormEvaluation T.linearW]

/-- Translations in the common kernel preserve the source, on every
fibre over the singular linear space as well as on the graph chart. -/
theorem cubicProjection_matrixTranslations [IsAlgClosed k] (I : Ideal (Poly k n)) (prime : I.IsPrime)
    (span : Submodule.span k (zeroLocus k I)=⊤) (L : Vec k n →ₗ[k] Vec k m)
    (onto : Function.Surjective L) (size : n=m+1) {F : Poly k m}
    (image : L '' zeroLocus k I={y | eval y F=0}) (T : CubicProjectionScrollMatrix I (linearPullback L) F)
    (z : Vec k n) (killed : z∈(T.coordinateMap L).ker) : ∀ x∈zeroLocus k I,x+z∈zeroLocus k I := by
  have radical := (vanishingIdeal_zeroLocus_eq_radical (K:=k) I).trans prime.radical
  let V := linearPullback L T.v
  have cut : V∉I := by
    intro h
    let v := (linearFormEvaluation T.linearV).comp L
    have all : Submodule.span k (zeroLocus k I)≤v.ker := Submodule.span_le.mpr
      (fun x hx ↦ (eval_linearPullback L x T.v).symm.trans (hx _ h))
    obtain ⟨y,_,one⟩ := T.normals 0 1
    obtain ⟨x,rfl⟩ := onto y
    exact one_ne_zero (one.symm.trans (all (span ▸ Submodule.mem_top (x:=x))))
  have same {G : Poly k m} (lin : G.IsHomogeneous 1) (zero : eval (L z) G=0) (x : Vec k n) :
      eval (L (x+z)) G=eval (L x) G := by
    change (linearFormEvaluation lin) (L (x+z))=_
    rw [L.map_add,map_add,show linearFormEvaluation lin (L z)=0 from zero,add_zero]; rfl
  have entries : T.coordinateMap L z=0 := killed
  have u := same T.linearU (congrFun entries 0)
  have v := same T.linearV (congrFun entries 1)
  have a := same T.linearA (congrFun entries 2)
  have b := same T.linearB (congrFun entries 3)
  have c := same T.linearC (congrFun entries 4)
  have w (x : Vec k n) : eval (x+z) T.w=eval x T.w := by
    change linearFormEvaluation T.linearW (x+z)=_
    rw [map_add,show linearFormEvaluation T.linearW z=0 from congrFun entries 5,add_zero]; rfl
  have openMove (x : Vec k n) (hx : x∈zeroLocus k I) (nz : eval (L x) T.v≠0) : x+z∈zeroLocus k I := by
    have data := (cubicProjection_matrixOpen I L onto size image T x nz).mp hx
    apply (cubicProjection_matrixOpen I L onto size image T _ ((v x).trans_ne nz)).mpr
    refine ⟨?_,by rw [u,v,a,w]; exact data.2⟩
    have formula (y : Vec k m) : eval y F=eval y T.u^2*eval y T.a+eval y T.u*eval y T.v*eval y T.b+eval y T.v^2*eval y T.c := by
      simpa only [map_add,map_mul,map_pow] using congrArg (eval y) T.equation
    rw [formula,u,v,a,b,c,←formula]; exact data.1
  intro x hx H hH
  have prod : V*affineTranslate z H∈I := by
    rw [←radical]
    intro y hy
    change eval y (V*affineTranslate z H)=0
    rw [map_mul,eval_linearPullback,affineTranslate_eval]
    by_cases hit : eval (L y) T.v=0
    · rw [hit,zero_mul]
    · exact mul_eq_zero_of_right _ (openMove y hy hit H hH)
  exact (affineTranslate_eval z x H).symm.trans (hx _ ((prime.mem_or_mem prod).resolve_left cut))

/-- The projection supplies both the equation of the image and the
contraction of the original ideal in these same linear coordinates. -/
theorem minimalCubic_matrixProjection [IsAlgClosed k] [CharZero k]
    (I : Ideal (Poly k (d+3))) (pi : IsProjectiveIdeal I)
    (span : Submodule.span k (zeroLocus k I)=⊤) (degree : DimDegree I d 3) :
    ∃ (L : Vec k (d+3) →ₗ[k] Vec k (d+2)) (F : Poly k (d+2)), Function.Surjective L ∧
      L '' zeroLocus k I={y | eval y F=0} ∧ geoForm 3 F ∧
      (∀ g : Poly k (d+2),linearPullback L g∈I ↔ F∣g) ∧ Nonempty (CubicProjectionScrollMatrix I (linearPullback L) F) := by
  obtain ⟨M,F,_,finite,_,kernel,form,⟨T⟩⟩ := minimalCubic_scrollMatrix I pi span degree
  let _ : I.IsPrime := pi.2.1
  let L := (M.map (Int.castRingHom k)).mulVecLin
  have image : L '' zeroLocus k I={y | eval y F=0} := by
    change intMap M '' zeroLocus k I=_
    rw [finiteProjection_image I M finite]
    change zeroLocus k (RingHom.ker (projectionMap I M).toRingHom)=_
    rw [kernel,zeroLocus_span]
    ext z; simp [aeval_eq_eval]
  have target := irreducibleHypersurface_span form.1 form.irreducible (by decide : 2≤3)
  have onto : Function.Surjective L := LinearMap.range_eq_top.mp (top_unique (by
    rw [←target,←image]; exact Submodule.span_le.mpr (by rintro _ ⟨x,_,rfl⟩; exact LinearMap.mem_range_self L x)))
  have pull : linearPullback L=aeval (projectionForms M) := by
    ext i : 1
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback,eval_X,aeval_X]
    exact (aeval_projectionForms M x i (K:=k)).symm
  rw [←pull] at T
  refine ⟨L,F,onto,image,form,fun g ↦ ?_,⟨T⟩⟩
  rw [pull,←Ideal.mem_span_singleton,←kernel]
  exact Ideal.Quotient.eq_zero_iff_mem.symm

/-- The original matrix over a surjective projection and its closed-point image. -/
theorem minimalCubic_linearMatrix [IsAlgClosed k] [CharZero k]
    (I : Ideal (Poly k (d+3))) (pi : IsProjectiveIdeal I)
    (span : Submodule.span k (zeroLocus k I)=⊤) (degree : DimDegree I d 3) :
    ∃ (L : Vec k (d+3) →ₗ[k] Vec k (d+2)) (F : Poly k (d+2)), Function.Surjective L ∧
      L '' zeroLocus k I={y | eval y F=0} ∧ Nonempty (CubicProjectionScrollMatrix I (linearPullback L) F) := by
  obtain ⟨L,F,onto,image,_,_,matrix⟩ := minimalCubic_matrixProjection I pi span degree
  exact ⟨L,F,onto,image,matrix⟩

/-- Every integral spanning cubic in codimension two has an ambient
space of vertex translations of dimension at least n−6. This statement
does not require the general minimal-degree classification. -/
theorem minimalCubic_vertexTranslations [IsAlgClosed k] [CharZero k]
    (I : Ideal (Poly k (d+3))) (pi : IsProjectiveIdeal I)
    (span : Submodule.span k (zeroLocus k I)=⊤) (degree : DimDegree I d 3) :
    ∃ U : Submodule k (Vec k (d+3)), d+3≤finrank k U+6 ∧
      ∀ z∈U, ∀ x∈zeroLocus k I,x+z∈zeroLocus k I := by
  obtain ⟨L,F,onto,image,⟨T⟩⟩ := minimalCubic_linearMatrix I pi span degree
  let E := T.coordinateMap L
  have dims := E.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at dims
  have cap := E.range.finrank_le.trans_eq (finrank_fin_fun k)
  exact ⟨E.ker,by omega,cubicProjection_matrixTranslations I pi.2.1 span L onto rfl image T⟩

end DimensionGrowth
