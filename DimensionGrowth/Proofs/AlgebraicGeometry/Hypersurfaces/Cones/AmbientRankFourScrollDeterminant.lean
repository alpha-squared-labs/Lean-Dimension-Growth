/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientSegreScrollParameters
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.AmbientReducedSections
import Mathlib.Algebra.MvPolynomial.Funext

/-! From the two actual component ideals to the bordered determinant
when the distinguished quadric has rank four. The assembled binary
block and its third column and row are also used for the conic. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
namespace ScrollMinorPresentation

variable {k : Type} [Field k] {n : ℕ} {I J : Ideal (Poly k n)} {Q G : Poly k n}

/-- Keep the first scroll's block and third column. The second
scroll's third column supplies the last row of the border. -/
def borderBlock (M : ScrollMinorPresentation I Q) (N : ScrollMinorPresentation J Q) : ScrollMatrixBlock k n :=
  ⟨M.entryForm 0 0,M.entryForm 0 1,M.entryForm 1 0,M.entryForm 1 1,
    M.entryForm 0 2,M.entryForm 1 2,N.entryForm 0 2,N.entryForm 1 2⟩

theorem borderBlock_quadric [Infinite k] (M : ScrollMinorPresentation I Q) (N : ScrollMinorPresentation J Q) :
    (M.borderBlock N).quadric=Q := by
  apply MvPolynomial.funext
  intro x
  apply Eq.trans _ (M.blockMap_det x)
  simp only [ScrollMatrixBlock.quadric,map_sub,map_mul,eval_functionalPolynomial,Matrix.det_fin_two]
  rfl

private theorem block_coordinates (M : ScrollMinorPresentation I Q) (N : ScrollMinorPresentation J Q)
    (x : Vec k n) (a b : Fin 2 → k) :
    M.blockMap x=vecMulVec a b ↔ let T := M.borderBlock N
      T.a x=a 0*b 0 ∧ T.b x=a 0*b 1 ∧ T.c x=a 1*b 0 ∧ T.d x=a 1*b 1 := by
  constructor
  · intro eq
    have v (i j) := congrFun (congrFun eq i) j
    exact ⟨v 0 0,v 0 1,v 1 0,v 1 1⟩
  · rintro ⟨aa,ab,ba,bb⟩
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact aa | exact ab | exact ba | exact bb

/-- For either rank of the quadric, one compatible decomposition
and wedge-product identity at every original point produces the actual
linear determinant of the residual cubic, with its specified minor. -/
theorem determinant_of_componentFactors [IsAlgClosed k] (M : ScrollMinorPresentation I Q)
    (N : ScrollMinorPresentation J Q) (hom : G.IsHomogeneous 3) (irr : Irreducible Q) (s : k)
    (factors : ∀ x,eval x Q=0 → ∃ a b : Fin 2 → k,M.blockMap x=vecMulVec a b ∧
      eval x G=s*((a 0*eval x (M.bottomRow 2)-a 1*eval x (M.topRow 2))*
        (b 0*eval x (N.bottomRow 2)-b 1*eval x (N.topRow 2)))) :
    ScrollMatrixBlock.determinantWithMinor Q G := by
  let T := M.borderBlock N
  have quad : T.quadric=Q := M.borderBlock_quadric N
  have localDet : ScrollMatrixBlock.determinantWithMinor T.quadric G := by
    apply T.determinantWithMinor_of_quadricPair hom (quad.symm ▸ irr) s
    intro x on
    obtain ⟨a,b,block,eq⟩ := factors x (quad ▸ on)
    obtain ⟨aa,ab,ba,bb⟩ := (block_coordinates M N x a b).mp block
    rw [T.adjugatePair_on_parameter x _ _ _ _ aa ab ba bb]
    simpa [T,borderBlock,entryForm_apply,entry] using eq
  exact quad ▸ localDet

/-- The rank-four projected quadric and its two actual scroll
components give the residual determinant with Q as its exact first minor. -/
theorem rankFour_determinant [IsAlgClosed k] [CharZero k] (M : ScrollMinorPresentation I Q)
    (N : ScrollMinorPresentation J Q) (rank : effective Q=4) (hom : G.IsHomogeneous 3)
    (irr : Irreducible Q) (proper : ¬Q∣G) (pair : Ideal.span {Q,G}=I⊓J)
    (prime : J.IsPrime) (distinct : ¬I≤J) : ScrollMatrixBlock.determinantWithMinor Q G := by
  obtain ⟨swap,P,V,pdet,vdet,aligned,_⟩ := M.rankFour_reframe N rank
  let N' := (N.changeBlockRows P pdet).changeBlockColumns V vdet
  obtain ⟨s,_,formula⟩ := M.twoRulings_scalar N' rank pair prime distinct swap aligned
  let T := M.borderBlock N'
  have quad : T.quadric=Q := M.borderBlock_quadric N'
  cases swap with
  | false =>
    exfalso
    apply T.sameRuling_impossible_of_not_dvd (quad.symm ▸ proper) (quad.symm ▸ irr) s
    intro x u v w z aa ab ba bb
    have block := (block_coordinates M N' x ![u,v] ![w,z]).mpr ⟨aa,ab,ba,bb⟩
    simpa [T,borderBlock,entryForm_apply,entry] using formula x ![u,v] ![w,z] block
  | true =>
    apply M.determinant_of_componentFactors N' hom irr s
    intro x hx
    have zero := (M.blockMap_det x).trans hx
    rw [Matrix.det_fin_two] at zero
    obtain ⟨u,v,w,z,aa,ab,ba,bb⟩ := ScrollMatrixBlock.segreBlock_parameters _ _ _ _ zero
    have block := (block_coordinates M N' x ![u,v] ![w,z]).mpr ⟨aa,ab,ba,bb⟩
    exact ⟨![u,v],![w,z],block,formula x _ _ block⟩

end ScrollMinorPresentation

namespace SpanningCubicProjection
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
variable {F : Poly k (n+1)} {S : Set (Vec k (n+1))} {p : Vec k (n+1)}

omit [IsAlgClosed k] [CharZero k] in
/-- Restore the actual centre after either rank of the residual
binary determinant has been recognized. -/
theorem determinant_of_projectedMinor (P : SpanningCubicProjection F S p)
    (residual : ScrollMatrixBlock.determinantWithMinor P.quadric P.residual) :
    ∃ L : Vec k (n+1) →ₗ[k] Mat k 3,∀ x,eval x F=(L x).det := by
  obtain ⟨L,val⟩ := innerProjection_determinant residual
  refine ⟨L.comp P.frame.symm.toLinearMap,fun x ↦ ?_⟩
  have eq := eval_linearPullback P.frame.toLinearMap (P.frame.symm x) F
  simpa only [P.equation,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply] using
    eq.symm.trans (P.equation ▸ val (P.frame.symm x))

/-- Once two minimal components containing the projected singular
locus are found, the rank-four case gives the actual original cubic
as a determinant. The projection centre and the original frame are retained. -/
theorem rankFour_componentDeterminant (P : SpanningCubicProjection F S p) (minimal : Claim.minimalDegree)
    (wide : 3≤n) (J₁ J₂ : Ideal (Poly k n)) (h₁ : J₁∈(Ideal.span {P.quadric,P.residual}).minimalPrimes)
    (h₂ : J₂∈(Ideal.span {P.quadric,P.residual}).minimalPrimes) (ne : J₁≠J₂)
    (z₁ : P.imageClosure⊆zeroLocus k J₁) (z₂ : P.imageClosure⊆zeroLocus k J₂) (rank : effective P.quadric=4) :
    ∃ L : Vec k (n+1) →ₗ[k] Mat k 3,∀ x,eval x F=(L x).det := by
  obtain ⟨⟨M⟩,⟨N⟩,_⟩ := P.twoScrollPresentations minimal wide J₁ J₂ h₁ h₂ ne z₁ z₂
  have all := (P.twoContainingComponents_scrolls minimal wide J₁ J₂ h₁ h₂ ne z₁ z₂).1
  obtain ⟨pair,prime,distinct⟩ := reducedPair_twoComponentIdeals _ _ _ (P.reducedPair (by omega)) all ne
  have residual := M.rankFour_determinant N rank P.residual_hom P.irreducible
    (P.irreducible.isRelPrime_iff_not_dvd.mp P.coprime) pair prime distinct
  exact P.determinant_of_projectedMinor residual

end SpanningCubicProjection
end DimensionGrowth
