/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.TernaryOutputs.NineTernaryReductionCertificate
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularPrimeBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineRationalModelInduction
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineShortFreeCount
import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryProjective
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPlaneModels

/-! Original heights for the nine-variable ground-field model of the nine-variable fourth-moment argument.
A coefficient certificate in the initial coordinates protects both residue
maps. The small prime window and the short-free condition apply to the same
original lattice box. -/
public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.NineRegular

/-- The good-prime box estimate gives the original low-coefficient range
in every ambient dimension at least ten. -/
theorem shortFreeHeight (moment : Claim.twoOutputMoment) (gauss : Claim.quadraticAndScalarSums)
    (projection : Claim.projectScalarStrata) (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (ten : 10≤n) :
    ∃ M≥(1:ℝ),sharp K n (fun F B ↦ (effective F=9 ∧ ternaryBlock F 6 true) ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B)) := by
  apply shortFreeSharp_of_integralBoxes K n ten (fun F ↦ effective F=9 ∧ ternaryBlock F 6 true)
  · rintro F a _ nz ⟨eff,shape⟩
    exact ⟨(congrArg (fun V : Submodule K (Poly K n) ↦ finrank K V) (scaled_partialSpan F id a nz)).trans eff,
      ternaryBlock_scale nz shape⟩
  intro D oneD
  obtain ⟨p,c,cp,T,box⟩ := primeBox_of_inputs moment gauss projection budget K n ten D oneD
  obtain ⟨d,certificate⟩ := reductionCertificate K n
  let H := max 1 (2*(d:ℝ))
  obtain ⟨T₀,primes⟩ := goodReduction_primePair good K H (4/5) (6/5) p (le_max_left ..) (by norm_num) (by norm_num)
  refine ⟨c,cp,D,oneD,max 2 (max T T₀),?_⟩
  rintro B high F hom width g geo ⟨eff,shape⟩ low free
  obtain ⟨two,time,select⟩ := (max_le_iff.trans (and_congr_right fun _ ↦ max_le_iff)).mp high
  obtain ⟨z,nz,size,keep⟩ := certificate F (B^(2:ℝ)) (by rw [Real.rpow_two];nlinarith) hom width geo eff shape
  have one : 1≤B := by linarith
  rw [←Real.rpow_mul_natCast (zero_le_one.trans one)] at size
  obtain ⟨I,J,small,big,apart,avI,avJ,char⟩ := primes B select z nz
    (size.trans (Real.rpow_le_rpow_of_exponent_le one (le_max_right ..)))
  let : I.IsMaximal := small.2.1.isMaximal small.1
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field I
  let _ := Ideal.Quotient.field J
  obtain ⟨overI,_,_⟩ := keep (𝓞 K ⧸ I) (Ideal.Quotient.mk I) avI
  obtain ⟨overJ,rank,model⟩ := keep (𝓞 K ⧸ J) (Ideal.Quotient.mk J) avJ
  exact box B time I J small big apart F hom overI.irreducible.ne_zero char overJ rank model low free

/-- All original vertex dimensions and heights in `Claim.nineVariableRationalModel`, with
`Claim.cubicSevenfolds` as the nine-coordinate base for the vertex induction. -/
theorem numberField (moment : Claim.twoOutputMoment) (gauss : Claim.quadraticAndScalarSums)
    (projection : Claim.projectScalarStrata) (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget)
    (seven : Claim.cubicSevenfolds) (strong : Claim.strongCoefficientCutoff) (ind : Claim.fixedFamilyInduction) :
    Claim.nineVariableRationalModel := by
  apply nineRationalModel_of_smallAmbient seven strong ind
  intro K _ _ n ten _
  obtain ⟨M,mo,bound⟩ := shortFreeHeight moment gauss projection good budget K n ten
  exact ⟨M,mo,bound.withEpsilon.monoFamily fun _ _ _ ⟨rank,model,low,free⟩ ↦ ⟨⟨rank,model⟩,low,free⟩⟩

/-- The bound for the nine-variable model with a ground-field presentation. At zero centre the
given ground-field frame permits exact character orthogonality in the six linear variables. -/
theorem ofManuscriptInputs : Inference.nineVariableRationalModel referenceEtale :=
  fun moment _ gauss budget seven strong ind good projection ↦
    numberField moment gauss projection good budget.2 seven strong ind

end DimensionGrowth.NineRegular
