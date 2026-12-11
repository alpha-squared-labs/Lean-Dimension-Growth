/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientRankFourScrollDeterminant
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientRankThreeMatching
import all DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollNormalCharts
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Coprime.Lemmas

/-! The third-column equations on the conic chart and the original
determinant in rank three. The two masks are the squares of the two
parameters. The chart product does not require either factor to stay
irreducible after pullback. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
namespace ScrollMinorPresentation

variable {k : Type} [Field k] {n : ℕ} {I J : Ideal (Poly k n)} {Q G : Poly k n}

/-- In a symmetric block frame every specified diagonal rank-one
decomposition lifts with its full set of original radical coordinates. -/
theorem conic_parameters [Infinite k] (M : ScrollMinorPresentation I Q) (sym : M.topRow 1=M.bottomRow 0)
    (r : ℕ) (E : Vec k (r+3) ≃ₗ[k] Vec k n)
    (frame : ∀ (t : Vec k r) (a b c : k),let x := E (Fin.append t ![a,b,c])
      eval x (M.topRow 0)=a ∧ eval x (M.topRow 1)=b ∧ eval x (M.bottomRow 1)=c) :
    ∃ (m : ℕ) (P : Fin n → Poly k m) (v : Fin 2 → Poly k m),
      IsRelPrime (v 0*v 0) (v 1*v 1) ∧ (∀ i j,aeval P (M.entry i j.castSucc)=v i*v j) ∧
      ∀ x (a : Fin 2 → k),M.blockMap x=vecMulVec a a → ∃ y,scrollParameterValue P y=x ∧ ∀ i,eval y (v i)=a i := by
  let P := inFrame E.toLinearMap (conicInput k r)
  let v (i : Fin 2) : Poly k (r+2) := X (i.natAdd r)
  have values (t : Vec k r) (a b : k) :
      scrollParameterValue P (Fin.append t ![a,b])=E (Fin.append t ![a*a,a*b,b*b]) :=
    (inFrame_value ..).trans (congrArg E (conicInput_value t a b))
  have coords (t : Vec k r) (a b c : k) : M.blockMap (E (Fin.append t ![a,b,c]))=!![a,b;b,c] := by
    obtain ⟨aa,ab,bb⟩ := frame t a b c
    ext i j
    fin_cases i <;> fin_cases j
    · exact (M.blockMap_apply ..).trans aa
    · exact (M.blockMap_apply ..).trans ab
    · exact (M.blockMap_apply ..).trans ((congrArg (eval _) sym.symm).trans ab)
    · exact (M.blockMap_apply ..).trans bb
  have masks : IsRelPrime (v 0) (v 1) :=
    conicScroll_masks (fun h ↦ (show (0 : Fin 2)≠1 by decide) (Fin.natAdd_injective 2 r h))
  refine ⟨r+2,P,v,by simpa only [pow_two] using (masks.pow_left.pow_right : IsRelPrime (v 0^2) (v 1^2)),?_,?_⟩
  · intro i j
    apply MvPolynomial.funext
    intro y
    let t (i : Fin r) := y (i.castAdd 2)
    let a := y ((0:Fin 2).natAdd r)
    let b := y ((1:Fin 2).natAdd r)
    have split : y=Fin.append t ![a,b] := by
      funext i
      cases i using Fin.addCases with
      | left i => rw [Fin.append_left]
      | right i => rw [Fin.append_right]; fin_cases i <;> rfl
    rw [split,scrollParameter_eval,values,←M.blockMap_apply,coords,map_mul]
    fin_cases i <;> fin_cases j <;> simp [v,Fin.append_right,mul_comm]
  · intro x a block
    obtain ⟨y,rfl⟩ := E.surjective x
    obtain ⟨t,b,c,d,rfl⟩ := ScrollMatrixBlock.splitThreeVector y
    have det := (coords t b c d).symm.trans block
    have rel (i j) := congrFun (congrFun det i) j
    have bb : b=a 0*a 0 := rel 0 0
    have bc : c=a 0*a 1 := rel 0 1
    have dd : d=a 1*a 1 := rel 1 1
    refine ⟨Fin.append t ![a 0,a 1],by rw [values,bb,bc,dd],fun i ↦ ?_⟩
    fin_cases i <;> simp [v,Fin.append_right]

/-- The two original scroll ideals imply the determinant in rank
three over the algebraic closure of any fixed number field. -/
theorem rankThree_determinant [IsAlgClosed k] [CharZero k] (L : ScrollMinorPresentation I Q)
    (R : ScrollMinorPresentation J Q) (rank : effective Q=3) (q : Q.IsHomogeneous 2)
    (c : G.IsHomogeneous 3) (irr : Irreducible Q) (pair : Ideal.span {Q,G}=I⊓J)
    (prime : J.IsPrime) (distinct : ¬I≤J) : ScrollMatrixBlock.determinantWithMinor Q G := by
  obtain ⟨M,N,r,E,aligned,symmetric,frame⟩ := L.rankThree_reframe R q irr rank
  obtain ⟨m,P,v,masks,first,lift⟩ := M.conic_parameters symmetric r E frame
  have old (i j : Fin 2) : N.entry i j.castSucc=M.entry i j.castSucc := MvPolynomial.funext fun x ↦
    (N.blockMap_apply ..).symm.trans ((congrFun (congrFun (aligned x) i) j).trans (M.blockMap_apply ..))
  have second (i j : Fin 2) : aeval P (N.entry i j.castSucc)=v i*v j := by rw [old,first]
  obtain ⟨s,_,scalar⟩ := scrollDivisors_scalar_of_chartIdeals _ _ _ _ masks
    (M.parameter_chart_product N pair prime distinct P v v v v first second 0 0 0 0 rfl)
    (M.parameter_chart_product N pair prime distinct P v v v v first second 1 1 1 1 rfl)
  apply M.determinant_of_componentFactors N c irr s
  intro x hx
  have sym : M.blockMap x 0 1=M.blockMap x 1 0 :=
    (M.blockMap_apply x 0 1).trans ((congrArg (eval x) symmetric).trans (M.blockMap_apply x 1 0).symm)
  have det := (M.blockMap_det x).trans hx
  rw [Matrix.det_fin_two,←sym] at det
  obtain ⟨u,w,aa,ab,bb⟩ := ScrollMatrixBlock.conicBlock_parameters _ _ _ det
  let a : Fin 2 → k := ![u,w]
  have block : M.blockMap x=vecMulVec a a := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact aa
    · exact ab
    · exact sym.symm.trans (ab.trans (mul_comm u w))
    · exact bb
  obtain ⟨y,above,values⟩ := lift x a block
  refine ⟨a,a,block,?_⟩
  simpa only [scrollParameter_eval,above,map_mul,map_sub,eval_C,values] using congrArg (eval y) scalar

end ScrollMinorPresentation

namespace SpanningCubicProjection
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
variable {F : Poly k (n+1)} {S : Set (Vec k (n+1))} {p : Vec k (n+1)}

/-- Once two minimal components contain the projection of the original
singular component, both possible ranks of the projected quadric give
an original-coordinate ternary determinant. -/
theorem twoCubicComponentDeterminant (P : SpanningCubicProjection F S p)
    (wide : 3≤n) (J₁ J₂ : Ideal (Poly k n)) (h₁ : J₁∈(Ideal.span {P.quadric,P.residual}).minimalPrimes)
    (h₂ : J₂∈(Ideal.span {P.quadric,P.residual}).minimalPrimes) (ne : J₁≠J₂)
    (z₁ : P.imageClosure⊆zeroLocus k J₁) (z₂ : P.imageClosure⊆zeroLocus k J₂) :
    ∃ L : Vec k (n+1) →ₗ[k] Mat k 3,∀ x,eval x F=(L x).det := by
  obtain ⟨⟨M⟩,⟨N⟩,ranks⟩ := P.twoCubicScrollPresentations wide J₁ J₂ h₁ h₂ ne z₁ z₂
  have both := (P.twoContainingComponents_cubicScrolls wide J₁ J₂ h₁ h₂ ne z₁ z₂).1
  obtain ⟨pair,prime,distinct⟩ := reducedPair_twoComponentIdeals _ _ _ (P.reducedPair (by omega)) both ne
  apply P.determinant_of_projectedMinor
  rcases ranks with three | four
  · exact M.rankThree_determinant N three P.quadric_hom P.residual_hom P.irreducible pair prime distinct
  · exact M.rankFour_determinant N four P.residual_hom P.irreducible
      (P.irreducible.isRelPrime_iff_not_dvd.mp P.coprime) pair prime distinct

/-- A determinant presentation from two distinct minimal components of the quadric–cubic
intersection containing the projected image. -/
theorem twoComponentDeterminant (P : SpanningCubicProjection F S p) (_minimal : Claim.minimalDegree)
    (wide : 3≤n) (J₁ J₂ : Ideal (Poly k n)) (h₁ : J₁∈(Ideal.span {P.quadric,P.residual}).minimalPrimes)
    (h₂ : J₂∈(Ideal.span {P.quadric,P.residual}).minimalPrimes) (ne : J₁≠J₂)
    (z₁ : P.imageClosure⊆zeroLocus k J₁) (z₂ : P.imageClosure⊆zeroLocus k J₂) :
    ∃ L : Vec k (n+1) →ₗ[k] Mat k 3,∀ x,eval x F=(L x).det :=
  P.twoCubicComponentDeterminant wide J₁ J₂ h₁ h₂ ne z₁ z₂

end SpanningCubicProjection
end DimensionGrowth
