/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoSpanCases
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilResidualBlock
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! The residual counting statement of `Claim.codimensionTwoSpan` in its three explicit
linear-algebraic cases. The geometric model is always surjective
from the original coordinates. -/

public noncomputable section
open Module
namespace DimensionGrowth

/-- The numbers are generic rank, common-radical dimension, cross
rank, and the size of the residual regular quotient, respectively. -/
@[expose] def Pencil.movingBlock {k : Type} [Field k] (P : Pencil k 6) (r f e s : ℕ) : Prop :=
  ¬P.regularModRadical ∧ ¬P.hasIsotropicFour ∧ ∃ (p : Vec k 2) (A : Submodule k (Vec k 6)),
    let W := P.maximalRadicalSpan
    let D := coordinateAnnihilator A
    (∀ t, (P.matrix t).rank ≤ (P.matrix p).rank) ∧ (P.matrix p).rank=r ∧ finrank k P.commonRadical=f ∧
    finrank k A=e ∧ finrank k D-finrank k W=s ∧ W ≤ D ∧ restrictedMatrixRadical (P.matrix p) D=W ∧
    ∀ t : Vec k 2, t≠0 → W.map (P.matrix t).mulVecLin=A ∧
      finrank k D-finrank k (restrictedMatrixRadical (P.matrix t) D)+2*e=(P.matrix t).rank

theorem Pencil.six_movingBlock_cases {k : Type} [Field k] [CharZero k] (P : Pencil k 6)
    (minimum : P.minRank 3) (moving : ¬P.regularModRadical) (noFour : ¬P.hasIsotropicFour) :
    P.movingBlock 4 1 1 2 ∨ P.movingBlock 5 0 1 3 ∨ P.movingBlock 5 0 2 1 := by
  obtain ⟨p,A,maximum,inside,image,rad,cases⟩ := P.six_movingResidualBlock minimum moving noFour
  have block {r f e s : ℕ} (rk : (P.matrix p).rank=r) (common : finrank k P.commonRadical=f)
      (cross : finrank k A=e) (size : finrank k (coordinateAnnihilator A)-finrank k P.maximalRadicalSpan=s) :
      P.movingBlock r f e s := ⟨moving,noFour,p,A,maximum,rk,common,cross,size,inside,rad,cross ▸ image⟩
  rcases cases with ⟨r,f,e,s⟩ | ⟨r,f,⟨e,s⟩ | ⟨e,s⟩⟩
  · exact Or.inl (block r f e s)
  · exact Or.inr (Or.inl (block r f e s))
  · exact Or.inr (Or.inr (block r f e s))

/-- Cubics in a given moving block outside the already counted `Claim.movingEightModel`
normal form. The dimension and span are measured on the original cubic. -/
@[expose] def sixMovingBlockFamily {K : Type} [Field K] {n : ℕ}
    (r f e s : ℕ) (F : Poly K n) : Prop :=
  singularCodim F 3 ∧ spanCase F 2 ∧ ¬movingEight (geometric F) ∧
    pencilCase F 6 (fun P ↦ P.movingBlock r f e s)

/-- Three counting inputs suffice for `Claim.codimensionTwoSpan`. All preceding rank and
isotropy alternatives have already been discharged. -/
theorem codimensionTwoSpan_of_movingBlockEstimates (hilbert : Claim.quadraticIdealOfSpan)
    (small : Claim.basesThroughFive) (large : Claim.largeCodimensionTwoSpan)
    (linear : Claim.maximalLinearComponent) (regular : Claim.eightVariableRegularQuotient)
    (moving : Claim.movingEightModel)
    (blocks : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      withEpsilon K n (fun F _ ↦ sixMovingBlockFamily 4 1 1 2 F) ∧
      withEpsilon K n (fun F _ ↦ sixMovingBlockFamily 5 0 1 3 F) ∧
      withEpsilon K n (fun F _ ↦ sixMovingBlockFamily 5 0 2 1 F)) : Claim.codimensionTwoSpan := by
  apply codimensionTwoSpan_of_sixMovingResidual hilbert small large linear regular moving
  intro K _ _ n
  obtain ⟨four,one,two⟩ := blocks K n
  apply (four.union (one.union two)).monoFamily
  rintro F B geo ⟨_,cod,span,nexplicit,P,eff,model,minimum,nreg,nfour⟩
  have family {r f e s} (block : P.movingBlock r f e s) : sixMovingBlockFamily r f e s F :=
    ⟨cod,span,nexplicit,P,eff,model,minimum,block⟩
  exact (P.six_movingBlock_cases minimum nreg nfour).imp family (Or.imp family family)

end DimensionGrowth
