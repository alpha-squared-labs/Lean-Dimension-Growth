/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightVariableOutputReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputClassification
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.CoprimeBinaryOutputCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalProjective
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! Removing the counted families from `Claim.eightVariableQuadricSpan` with the constants in the
short-vertex radii chosen before both the form and the height. -/

@[expose] public noncomputable section
open Module
namespace DimensionGrowth

/-- Residual flags after the rational and conjugate small radicals and
the small original section vertex have already been counted. -/
def remainingSharedRootFlag {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (B a : ℝ) : Prop :=
  ¬spanCase F 4 ∧ (¬∃ P : ConjugateRadicalFlags F, geometricPlaneHeight K P.first ≤ a*B^2) ∧
    ∃ (H : Submodule K (Vec K n)) (A S : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
    normalFlag (geometric F) A S (baseSpace H) R ∧ finrank (Alg K) S+3=n ∧ (R=3 ∨ R=4) ∧
    sharedRootBinaryOutput (geometric F) S (baseSpace H) ∧ ¬polarTest (geometric F) A S (baseSpace H) ∧
    (¬∃ U : Submodule K (Vec K n), A=baseSpace U ∧ planeHeight U ≤ a*B^2 ∧ finrank K U+8-n ∈ [1,2]) ∧
    ¬(3 ≤ finrank K (sectionVertexSpace F H) ∧
      planeHeight (sectionVertexSpace F H) ≤ a*B^((finrank K (sectionVertexSpace F H):ℝ)/3))

theorem eightVariableQuadricSpan_of_sharedRoot
    (six : Claim.cubicSixfolds) (seven : Claim.cubicSevenfolds)
    (ind : Claim.fixedFamilyInduction) (strong : Claim.strongCoefficientCutoff) (flags : Claim.descendedQuadricFlag)
    (polar : Claim.eightVariablePolarTest) (hessian : Claim.eightVariableHessian)
    (linear : Claim.maximalLinearComponent) (sectionCount : Claim.invariantVertexSmallHeight)
    (boxes : Claim.boxesAndGrid) (pair : Claim.conjugateRadicalPair)
    (remaining : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n → ∃ a ≥ (1:ℝ), ∃ M ≥ (1:ℝ),
      withEpsilon K n (fun F B ↦ effective F=8 ∧ singularCodim F 3 ∧ quadricSpan F ∧
        coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧ remainingSharedRootFlag F B a)) :
    Claim.eightVariableQuadricSpan := by
  apply eightVariableQuadricSpan_of_remainingOutputs six seven ind strong flags polar hessian linear sectionCount
  intro K _ _ n hn
  obtain ⟨a,ha,r,hr,rest⟩ := remaining K n hn
  obtain ⟨s,hs,square⟩ := squareOutput_projective polar hessian linear sectionCount K n hn
  obtain ⟨t,ht,full⟩ := fullBinaryOutput_projective polar sectionCount K n hn
  obtain ⟨u,hu,basefree⟩ := coprimeBinaryOutput_projective polar hessian linear sectionCount K n hn
  obtain ⟨v,hv,conjugate⟩ := conjugateRadicals_projective boxes pair K n hn a ha
  let M := max (max s t) (max (max u v) r)
  have sl : s ≤ M := (le_max_left ..).trans (le_max_left ..)
  have tl : t ≤ M := (le_max_right ..).trans (le_max_left ..)
  have ul : u ≤ M := ((le_max_left ..).trans (le_max_left ..)).trans (le_max_right ..)
  have vl : v ≤ M := ((le_max_right ..).trans (le_max_left ..)).trans (le_max_right ..)
  have rl : r ≤ M := (le_max_right ..).trans (le_max_right ..)
  refine ⟨a,ha,M,hr.trans rl,?_⟩
  intro η pos
  obtain ⟨C,hC,count⟩ := (square.union (full.union (basefree.union (conjugate.union rest)))) η pos
  refine ⟨C,hC,?_⟩
  rintro F geo B big ⟨eff,cod,quad,low,free,nonlinear,H,A,S,R,flag,size,lo,hi,ntest,nzero,none,large,vertex⟩
  have smaller {b : ℝ} (h : b ≤ M) : shortFree F (b*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i w ↦ (hx.2.2 i w).trans (mul_le_mul_of_nonneg_right h (by linarith))⟩
  have width : finrank (Alg K) S+2=finrank (Alg K) (baseSpace H) := by have := flag.2.2.1; omega
  have hom := geo.1.map (algebraMap K (Alg K))
  apply count F geo B big
  rcases normalFlag_binaryOutputClassification hom flag width with zero | one | sq | three | cop | root
  · exact (nzero zero).elim
  · exact (none ⟨_,one⟩).elim
  · exact Or.inl ⟨eff,cod,quad,low,smaller sl,H,A,S,R,flag,size,lo,sq⟩
  · exact Or.inr (Or.inl ⟨eff,cod,quad,low,smaller tl,H,A,_,S,R,flag,size,lo,three⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨eff,cod,quad,low,smaller ul,H,A,_,S,R,flag,size,lo,cop⟩))
  right; right; right
  by_cases smallPair : ∃ P : ConjugateRadicalFlags F, geometricPlaneHeight K P.first ≤ a*B^2
  · exact Or.inl ⟨eff,cod,low,smaller vl,smallPair⟩
  have notFive : ¬5 ≤ R := by
    intro five
    obtain ⟨P,two,_⟩ := root
    have dim := P.rank_add_vertex
    exact ntest (normalFlag_polarTest_of_twoBinaryOutputs hom flag five width (by omega))
  exact Or.inr ⟨eff,cod,quad,low,smaller rl,nonlinear,smallPair,H,A,S,R,flag,size,by omega,root,ntest,large,vertex⟩

end DimensionGrowth
