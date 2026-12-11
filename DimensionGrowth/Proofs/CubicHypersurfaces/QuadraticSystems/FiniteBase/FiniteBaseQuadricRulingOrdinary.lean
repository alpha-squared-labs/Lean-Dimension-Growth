/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseQuadricRulingFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollEndpointPencils
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricEndpointGeometry
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricOrdinaryBase
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.QuadraticLevelDimension
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicMatrixGraph
import Mathlib.Algebra.MvPolynomial.Funext

/-! A three-dimensional endpoint on the finite-base quadratic cone costs
two conditions. Away from three conditions its actual top components have
at least four independent affine directions. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.FiniteBaseQuadricRuling
open SingleLineOrdinaryRuling
variable {k : Type} [Field k] {M : NormalForms k 4 4}

/-- Extract the two quotient maps from the binary-square polynomial
identities, for arbitrary projective base. -/
theorem squareBlock_exists [Infinite k] (square : M.hasBinarySquareOutputs) : Nonempty (SquareBlock M) := by
  obtain ⟨c,s,a,b,ci,ns,ha,hb,q₀,q₁,q₂⟩ := square
  simp only [Function.comp_apply] at q₀ q₁ q₂
  let H := Fintype.linearCombination k M.outputs ∘ c
  have ind : LinearIndependent k H := ci.map' _ (LinearMap.ker_eq_bot.mpr M.independent.fintypeLinearCombination_injective)
  let P : Vec k 4 →ₗ[k] Vec k 2 := LinearMap.pi ![linearFormEvaluation ha,linearFormEvaluation hb]
  let R : Vec k 4 →ₗ[k] Vec k 3 := s⁻¹ • Matrix.mulVecLin c
  have split (x : Vec k 4) : P x=![eval x a,eval x b] := by funext i;fin_cases i <;> rfl
  have onto : Function.Surjective P := by
    by_contra bad
    obtain ⟨f,nf,ker⟩ := P.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (fun ht ↦ bad (LinearMap.range_eq_top.mp ht)))
    let E := dotProductEquiv k (Fin 2)
    let w := E.symm f
    have fw : E w=f := E.apply_symm_apply f
    have orth (x : Vec k 4) : w 0*eval x a+w 1*eval x b=0 := by
      have h : w ⬝ᵥ (P x)=0 := (DFunLike.congr_fun fw (P x)).trans (ker (LinearMap.mem_range_self P x))
      simpa [split,dotProduct,Fin.sum_univ_two] using h
    have rel : Fintype.linearCombination k H ![w 0,w 1,0]=0 := by
      apply MvPolynomial.funext
      intro x
      change eval x (∑ i,(![w 0,w 1,0] i) • H i)=_
      simp [Fin.sum_univ_three,H,q₀,q₁,smul_eq_C_mul]
      linear_combination s*eval x a*orth x
    have eq : (![w 0,w 1,0]:Vec k 3)=0 := ind.fintypeLinearCombination_injective (rel.trans (map_zero _).symm)
    have wz : w=0 := by funext i;fin_cases i;exact congrFun eq 0;exact congrFun eq 1
    exact nf (fw.symm.trans (wz ▸ E.map_zero))
  refine ⟨⟨P,R,onto,?_,?_⟩⟩
  · intro x
    obtain ⟨y,hy⟩ := ci.mulVec_surjective (s • x)
    exact ⟨y,show s⁻¹ • (c *ᵥ y)=x by rw [hy,inv_smul_smul₀ ns]⟩
  intro x
  have ev (i : Fin 3) : c i ⬝ᵥ M.mapValue x=eval x (Fintype.linearCombination k M.outputs (c i)) := by
    simp [NormalForms.mapValue,Fintype.linearCombination_apply,dotProduct,smul_eq_C_mul]
  funext i
  change s⁻¹*(c i ⬝ᵥ M.mapValue x)=_
  rw [ev,split]
  fin_cases i <;> simp [binarySquare,q₀,q₁,q₂,ns,mul_assoc]

namespace SquareBlock
variable (B : SquareBlock M) [IsAlgClosed k]

private def cone : Poly k 4 := linearPullback B.R (X 0*X 2-X 1^2)

omit [IsAlgClosed k] in
private theorem cone_eval (v : Vec k 4) : eval v B.cone=SquareProjection.determinant (B.R v) := by
  simp [cone,SquareProjection.determinant,eval_linearPullback]

omit [IsAlgClosed k] in
private theorem cone_nonzero : B.cone≠0 := by
  obtain ⟨v,eq⟩ := B.ontoR ![1,0,1]
  intro z
  have ev := B.cone_eval v
  simp [z,eq,SquareProjection.determinant] at ev

private theorem pencil (finite : M.base.Finite) (p v : Vec k 4)
    (large : 3≤affineDim (twoEndpointFiber M p v)) (s a : k) :
    eval (s • v+a • M.mapValue p) B.cone=0 := by
  apply SingleLineCubicScroll.endpointPencil_in_closure (M:=M)
    (fun y _ ↦ affineDim_le_of_dimAtMost (normalForms_finiteBase_fibers M finite y)) p v large s a B.cone
  rintro _ ⟨x,rfl⟩
  change eval (M.mapValue x) B.cone=0
  rw [B.cone_eval,B.read]
  simp [SquareProjection.determinant,binarySquare];ring

private theorem ruling (finite : M.base.Finite) (p v : Vec k 4) (np : B.P p≠0)
    (large : 3≤affineDim (twoEndpointFiber M p v)) : ∃ s : k,B.R v=s • B.R (M.mapValue p) := by
  have a := B.pencil finite p v large 1 0
  have b := B.pencil finite p v large 1 1
  simp only [one_smul,zero_smul,add_zero,B.cone_eval,map_add,B.read] at a b
  obtain ⟨s,eq⟩ := SquareProjection.conic_line np a b
  exact ⟨s,by rw [B.read];exact eq⟩

private theorem kernel_codim (finite : M.base.Finite) :
    codimAtLeast {z : Vec k (4+4) | B.P (front (n:=4) z)=0 ∧ 3≤affineDim (twoEndpointFiber M (front z) (back z))} 3 := by
  let A (i : Fin 2) : Poly k 4 := linearPullback B.P (X i)
  let U : DimensionGrowth.Chart k 4 := ⟨List.ofFn A,[]⟩
  let V : DimensionGrowth.Chart k 4 := ⟨[B.cone],[]⟩
  have ker (x : Vec k 4) : x∈U.carrier ↔ x∈B.P.ker := by
    change (_ ∧ _) ↔ B.P x=0
    simp only [U,List.forall_mem_ofFn_iff,A,eval_linearPullback,eval_X,List.not_mem_nil,false_implies,implies_true,and_true,funext_iff,Pi.zero_apply]
  have rk := B.P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr B.ontoP,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
  have small : dimAtMost U.carrier 2 := dimAtMost_subset (fun x hx ↦ (ker x).mp hx)
    (dimAtMost_of_affineDim_le (B.P.ker : Set (Vec k 4)) (by rw [subspace_affineDim,show finrank k B.P.ker=2 by omega]))
  have cut : dimAtMost V.carrier 3 := dimAtMost_subset (fun x hx ↦ hx.1 B.cone (by simp [V])) (hypersurface_dimAtMost B.cone_nonzero)
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=5) (dimAtMost_subset ?_ (U.product_dimension V small cut))⟩
  intro z hz
  apply (U.product_mem V z).mpr
  change front (n:=4) z∈U.carrier ∧ back (m:=4) z∈V.carrier
  refine ⟨(ker _).mpr hz.1,?_⟩
  have h := B.pencil finite (front (n:=4) z) (back (m:=4) z) hz.2 1 0
  simpa [V,DimensionGrowth.Chart.carrier] using h

include B in
/-- All dimension-three fibres of the actual nonzero endpoint family
have two conditions on the original pair of displacement and frequency. -/
theorem large_codim (finite : M.base.Finite) :
    codimAtLeast {z : Vec k (4+4) | 3≤affineDim (twoEndpointFiber M (front z) (back z))} 2 := by
  have dim := B.R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr B.ontoR,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  obtain ⟨e,_,all⟩ := finrank_eq_one_iff'.mp (show finrank k B.R.ker=1 by omega)
  obtain ⟨_,size⟩ := SingleLineOrdinaryRuling.rulingPairs_size
  have cost : codimAtLeast (SingleLineOrdinaryRuling.rulingPairs M e.val) 2 :=
    Or.inr ⟨by decide,affineDim_le_of_dimAtMost (size k M e.val).2⟩
  apply codim_subset _ (codimAtLeast_union cost
    (codim_subset Set.Subset.rfl (B.kernel_codim finite) (by decide : 2≤3))) le_rfl
  intro z hz
  by_cases zero : B.P (front (n:=4) z)=0
  · exact Or.inr ⟨zero,hz⟩
  obtain ⟨a,eq⟩ := B.ruling finite (front (n:=4) z) (back (m:=4) z) zero hz
  let y : B.R.ker := ⟨back (m:=4) z-a • M.mapValue (front (n:=4) z),by simp [LinearMap.mem_ker,eq]⟩
  obtain ⟨b,h⟩ := all y
  have hb : b • e.val=back (m:=4) z-a • M.mapValue (front (n:=4) z) := congrArg Subtype.val h
  exact Or.inl ⟨a,b,by rw [hb];abel⟩

include B in
/-- Every three-dimensional fibre having a top component with fewer than
four actual Fourier directions belongs to the three-condition base. -/
theorem deficient_codim [NeZero (2:k)] (finite : M.base.Finite) :
    codimAtLeast {z : Vec k (4+4) | affineDim (twoEndpointFiber M (front z) (back z))=3 ∧
      ∃ C,topComponent (twoEndpointFiber M (front z) (back z)) C 3 ∧
        finrank k (outputDirections (segreEndpointCoefficients M (front z)) C)<4} 3 := by
  apply codim_subset _ (codimAtLeast_union (B.kernel_codim finite) (trilinear_proportional_codim M)) le_rfl
  rintro z ⟨dim,C,top,low⟩
  by_cases zero : B.P (front (n:=4) z)=0
  · exact Or.inl ⟨zero,dim.ge⟩
  by_cases prop : back (m:=4) z∈k ∙ M.mapValue (front (n:=4) z)
  · obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp prop
    exact Or.inr ⟨a,eq.symm⟩
  obtain ⟨a,eq⟩ := B.ruling finite (front (n:=4) z) (back (m:=4) z) zero dim.ge
  exact (low.not_ge (B.topComponent_fourDirections finite zero eq prop C dim top)).elim

end SquareBlock
end DimensionGrowth.FiniteBaseQuadricRuling
