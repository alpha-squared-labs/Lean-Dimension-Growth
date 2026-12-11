/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricGroundFlagRows
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricMarkedEndpointAdmissible
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPairNormalFlags
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareRadicalHessian
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.RestrictedHessianRankExtension
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuotientFieldModel
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.FourOutputFlagPolars
import all DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexReductionMatrix
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputSingularSpan

/-! A rational span in the local claim recovers a residue-field flag of
the prescribed transverse rank and a nonzero binary output over the
same residue field. No rationality of the specified radical is assumed. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (2:Alg k)] {n R : ℕ}

omit [NeZero (2:Alg k)] in
theorem normalFlag_overField_of_span {L : Type} [Field L] [Algebra k L] [NeZero (2:L)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A : Submodule L (Vec L n)} {S H : Submodule k (Vec k n)}
    (flag : normalFlag (map (algebraMap k L) F) A (planeFieldExtension L S) (planeFieldExtension L H) R) :
    ∃ A₀ : Submodule k (Vec k n), normalFlag F A₀ S H R := by
  let ι := algebraMap k L
  have hd := flag.2.2.1
  rw [planeFieldExtension_finrank] at hd
  have proper : H≠⊤ := by rintro rfl; rw [finrank_top,finrank_fin_fun] at hd;omega
  obtain ⟨f,nf,sub⟩ := H.exists_le_ker_of_lt_top proper.lt_top
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nf
  rw [finrank_fin_fun] at dim
  have ker : H=f.ker := Submodule.eq_of_le_of_finrank_eq sub (by omega)
  let y := (dotProductEquiv k (Fin n)).symm f
  have ny : y≠0 := (dotProductEquiv k _).symm.map_ne_zero_iff.mpr nf
  have hy : (H:Set _)={x | dot y x=0} := by
    ext x
    rw [ker]
    change f x=0 ↔ (dotProductEquiv k (Fin n) y) x=0
    rw [show dotProductEquiv k (Fin n) y=f from (dotProductEquiv k _).apply_symm_apply _]
  have embed (W : Submodule k (Vec k n)) {z : Vec k n} (hz : z∈W) : extendVec ι z∈planeFieldExtension L W :=
    Submodule.subset_span ⟨z,hz,rfl⟩
  have sh : S≤H := by
    intro x hx
    have m : x∈planeFieldPoints k (planeFieldExtension L H) := flag.2.1 (embed S hx)
    exact (show planeFieldPoints k (planeFieldExtension L H)=H from planeFieldPoints_extension H) ▸ m
  obtain ⟨B,r,ground⟩ := normalFlag_of_tangentHyperplane hom hd y ny hy S sh (fun x hx z hz ↦ ι.injective
    ((evalPolar_extension ι F x z).trans ((normalFlag_sectionTangents flag (embed S hx) (embed H hz)).trans ι.map_zero.symm)))
  obtain ⟨p,out⟩ := SetLike.exists_notMem_of_ne_top H proper
  have off : extendVec ι p ∉ planeFieldExtension L H := fun hp ↦ out
    ((show planeFieldPoints k (planeFieldExtension L H)=H from planeFieldPoints_extension H) ▸ (show p∈planeFieldPoints k (planeFieldExtension L H) from hp))
  have cmp := restrictedHessianRank_overField (L:=L) F p S
  have geom : restrictedMatrixRadical (hessian (map (algebraMap k L) F) (extendVec (algebraMap k L) p)) (planeFieldExtension L S)=A :=
    offCentre_restrictedRadical (F:=map (algebraMap k L) F) (hom.map _) flag off
  rw [offCentre_restrictedRadical hom ground out,geom,planeFieldExtension_finrank] at cmp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rg⟩ := (show normalFlag F B S H r from ground)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rf⟩ := flag
  rw [planeFieldExtension_finrank] at rf
  exact ⟨B,(show r=R by omega) ▸ ground⟩

theorem normalFlag_ground_of_span {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A : Submodule (Alg k) (Vec (Alg k) n)} {S H : Submodule k (Vec k n)}
    (flag : normalFlag (geometric F) A (baseSpace S) (baseSpace H) R) :
    ∃ A₀ : Submodule k (Vec k n), normalFlag F A₀ S H R :=
  normalFlag_overField_of_span (L:=Alg k) hom flag

omit [NeZero (2:Alg k)] in
theorem normalFlag_positive_overField {L : Type} [Field L] [Algebra k L] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {S H : Submodule k (Vec k n)} (sh : S≤H)
    (pos : ∃ d∈planeFieldExtension L S, ∃ x∈planeFieldExtension L H, eval x (polar (map (algebraMap k L) F) d)≠0) :
    ∃ d∈S, ∃ x∈H, eval x (polar F d)≠0 := by
  classical
  let ι := algebraMap k L
  by_contra! vanish
  let E := sectionVertexSpace (map (algebraMap k L) F) (planeFieldExtension L H)
  have contains : planeFieldExtension L S≤E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨d,ds,rfl⟩
    refine ⟨Submodule.subset_span ⟨d,sh ds,rfl⟩,?_⟩
    let b := finBasis k H
    let T := frameEmbedding b
    have zero : linearPullback T (polar F d)=0 := quadraticGrid_vanish _
      (homogeneous_linearPullback T (cubicPolar_homogeneous hom d)).totalDegree_le (fun u ↦
        (eval_linearPullback ..).trans (vanish d ds _ (b.equivFun.symm (quadraticGridPoint u)).property))
    have mapped := congrArg (MvPolynomial.map ι) zero
    rw [linearPullback_baseChange,map_zero] at mapped
    intro x hx
    obtain ⟨u,rfl⟩ : x∈(T.toMatrix'.map ι).mulVecLin.range := (frameEmbedding_overField (L:=L) b).2.symm ▸ hx
    have polarMap : map ι (polar F d)=polar (map ι F) (extendVec ι d) := by
      simp only [polar,extendVec,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,pderiv_map]
    rw [←polarMap,←eval_linearPullback (T.toMatrix'.map ι).mulVecLin]
    exact (congrArg (eval u) mapped).trans (map_zero _)
  obtain ⟨d,ds,x,xh,nz⟩ := pos
  exact nz ((contains ds).2 x xh)

omit [NeZero (2:Alg k)] in
theorem normalFlag_positive_ground {F : Poly k n} (hom : F.IsHomogeneous 3)
    {S H : Submodule k (Vec k n)} (sh : S≤H)
    (pos : ∃ d∈baseSpace S, ∃ x∈baseSpace H, eval x (polar (geometric F) d)≠0) :
    ∃ d∈S, ∃ x∈H, eval x (polar F d)≠0 :=
  normalFlag_positive_overField (L:=Alg k) hom sh pos

end DimensionGrowth
