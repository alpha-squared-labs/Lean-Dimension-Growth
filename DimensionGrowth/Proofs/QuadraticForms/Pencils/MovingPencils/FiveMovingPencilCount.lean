/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.FiveMovingPencilWeight
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.Algebra.MvPolynomial.Funext

/-! The rank-five moving families over any fixed number field,
including all vertex dimensions, in the original arithmetic coordinates. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

@[expose] def fiveMovingPencil {k : Type} [Field k] (P : Pencil k 6) : Prop :=
  P.movingBlock 5 0 1 3 ∨ P.movingBlock 5 0 2 1

private theorem fiveMovingFamily_iff {K : Type} [Field K] [CharZero K] {n : ℕ} (F : Poly K n) :
    singularCodim F 3 ∧ pencilCase F 6 fiveMovingPencil ↔ ∃ G : Poly K 8,
      (singularCodim G 3 ∧ pencilCase G 6 fiveMovingPencil) ∧ presents F (fun x ↦ eval x G) := by
  have transfer (G : Poly K 8) (L : Vec K n →ₗ[K] Vec K 8) (onto : Function.Surjective L)
      (value : ∀ x,eval x F=eval (L x) G) : singularCodim F 3 ↔ singularCodim G 3 :=
    singularCodim_surjectiveQuotient_of_pullback L onto (MvPolynomial.funext fun x ↦
      (value x).trans (eval_linearPullback L x G).symm) 3
  constructor
  · rintro ⟨cod,form⟩
    obtain ⟨G,pg,L,h,v⟩ := (pencilCase_effectivePresentation 6 fiveMovingPencil F).mp form
    exact ⟨G,⟨(transfer G L h v).mp cod,pg⟩,L,h,v⟩
  · rintro ⟨G,⟨cod,pg⟩,L,h,v⟩
    exact ⟨(transfer G L h v).mpr cod,(pencilCase_effectivePresentation 6 fiveMovingPencil F).mpr ⟨G,pg,L,h,v⟩⟩

/-- The sixfold and sevenfold estimates start induction on the number
of vertex variables. At a short-free member, the original quotient
frame satisfies the rectangular estimate by the two cross calculations. -/
theorem fiveMovingPencil_count (six : Claim.cubicSixfolds) (seven : Claim.cubicSevenfolds)
    (strong : Claim.strongCoefficientCutoff) (ind : Claim.fixedFamilyInduction)
    (frames : Claim.quotientMonomials) (rect : Claim.eightWeightAlternatives)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ pencilCase F 6 fiveMovingPencil) := by
  by_cases below : n<8
  · intro ε _
    refine ⟨1,zero_lt_one,?_⟩
    rintro F _ _ _ ⟨_,P,rank,_⟩
    have := effective_le_variables F
    omega
  by_cases eight : n=8
  · subst n
    have base : withEpsilon K 8 (fun _ _ ↦ True) := fun ε h ↦ cubicEstimate_of_variety (six K 7 ε h)
    exact base.monoFamily fun _ _ _ _ ↦ trivial
  let family (G : Poly K 8) := singularCodim G 3 ∧ pencilCase G 6 fiveMovingPencil
  have base : withEpsilon K 9 (fun _ _ ↦ True) := fun ε h ↦ cubicEstimate_of_variety (seven K 8 ε h)
  obtain ⟨j,rfl⟩ : ∃ j,n=8+j := ⟨n-8,by omega⟩
  have lift := ind K 8 1 family (by decide) (base.monoFamily (fun _ _ _ _ ↦ trivial))
  apply (lift ?_ j (by omega)).monoFamily
  · exact fun F _ _ good ↦ (fiveMovingFamily_iff F).mp good
  intro a ha
  let N := 8+a+1
  have hn : 10≤N := by dsimp [N]; omega
  obtain ⟨A,one,get⟩ := frames K N 8
  refine ⟨A,zero_lt_one.trans one,((strong K N).union (rect K N A hn one.le)).monoFamily ?_⟩
  rintro F B geo ⟨present,free⟩
  by_cases high : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,high⟩
  obtain ⟨cod,P,rank,model,_,block⟩ := (fiveMovingFamily_iff F).mpr present
  obtain ⟨G,w,frame⟩ := get F geo rank
  have weights := frame.choose_spec.2.2.1
  have geometricWeights : normalWeights (geometric G) w := by
    refine ⟨weights.1,fun k hk ↦ weights.2 k ?_⟩
    simpa only [geometric,support_map_of_injective _ (algebraMap K (Alg K)).injective] using hk
  have hom := ((surjectiveQuotient_geoForm frame.choose frame.choose_spec.1 geo frame.choose_spec.2.1).1).map
    (algebraMap K (Alg K))
  have bound := P.fiveMovingBlock_weight hom (P.hasModel_quotientFrame rank frame model) w geometricWeights block
  have normal : ¬singularCodim F 1 := by
    rintro ⟨d,dim,eq⟩
    obtain ⟨d',dim',eq'⟩ := cod
    have same : d=d' := by exact_mod_cast dim.symm.trans dim'
    omega
  refine Or.inr ⟨rank,normal,le_of_not_ge high,free,G,w,frame,?_⟩
  by_cases large : 1/2<Finset.univ.sup' Finset.univ_nonempty w
  · exact Or.inl ⟨large,bound⟩
  · exact Or.inr ⟨le_of_not_gt large,by linarith only [bound,le_of_not_gt large]⟩

/-- After the rank-five count, only conversion of the rank-four
moving model (or an equivalent direct estimate) remains in `Claim.codimensionTwoSpan`. -/
theorem codimensionTwoSpan_of_rankFourEstimate (hilbert : Claim.quadraticIdealOfSpan)
    (small : Claim.basesThroughFive) (large : Claim.largeCodimensionTwoSpan)
    (linear : Claim.maximalLinearComponent) (regular : Claim.eightVariableRegularQuotient) (moving : Claim.movingEightModel)
    (six : Claim.cubicSixfolds) (seven : Claim.cubicSevenfolds) (strong : Claim.strongCoefficientCutoff)
    (ind : Claim.fixedFamilyInduction) (frames : Claim.quotientMonomials) (rect : Claim.eightWeightAlternatives)
    (four : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      withEpsilon K n (fun F _ ↦ sixMovingBlockFamily 4 1 1 2 F)) : Claim.codimensionTwoSpan := by
  apply codimensionTwoSpan_of_movingBlockEstimates hilbert small large linear regular moving
  intro K _ _ n
  have five := fiveMovingPencil_count six seven strong ind frames rect K n
  refine ⟨four K n,five.monoFamily ?_,five.monoFamily ?_⟩
  · rintro F B geo ⟨cod,_,_,P,eff,model,minimum,block⟩
    exact ⟨cod,P,eff,model,minimum,Or.inl block⟩
  · rintro F B geo ⟨cod,_,_,P,eff,model,minimum,block⟩
    exact ⟨cod,P,eff,model,minimum,Or.inr block⟩

end DimensionGrowth
