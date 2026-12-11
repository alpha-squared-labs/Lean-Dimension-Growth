/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.ZeroOutputSectionCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FixedFamilies.NonsingularOutputCount
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanInduction
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalVertex
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! What remains of `Claim.eightVariableQuadricSpan` after counting the zero and nonsingular single
outputs and applying the polar test on the original flag. All the other
estimates are applied with constants fixed before the cubic or height. -/

@[expose] public noncomputable section
open Module
namespace DimensionGrowth

def remainingEightOutputFlag {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (B A₀ : ℝ) : Prop :=
  ¬spanCase F 4 ∧ ∃ (H : Submodule K (Vec K n)) (A S : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
    normalFlag (geometric F) A S (baseSpace H) R ∧ finrank (Alg K) S+3=n ∧ 3 ≤ R ∧ R ≤ 5 ∧
    ¬polarTest (geometric F) A S (baseSpace H) ∧ ¬S ≤ sectionVertexSpace (geometric F) (baseSpace H) ∧
    (¬∃ E, oneBinaryOutput (geometric F) E S (baseSpace H)) ∧
    (¬∃ U : Submodule K (Vec K n), A=baseSpace U ∧ planeHeight U ≤ A₀*B^2 ∧ finrank K U+8-n ∈ [1,2]) ∧
    ¬(3 ≤ finrank K (sectionVertexSpace F H) ∧
      planeHeight (sectionVertexSpace F H) ≤ A₀*B^((finrank K (sectionVertexSpace F H):ℝ)/3))

/-- Only the remaining original flags have to be estimated. In particular
the elimination works simultaneously for every possible true vertex rank,
including the two low-dimensional initial projective cases. -/
theorem eightVariableQuadricSpan_of_remainingOutputs
    (six : Claim.cubicSixfolds) (seven : Claim.cubicSevenfolds)
    (ind : Claim.fixedFamilyInduction) (strong : Claim.strongCoefficientCutoff)
    (flags : Claim.descendedQuadricFlag) (polarBound : Claim.eightVariablePolarTest)
    (hessianBound : Claim.eightVariableHessian) (linearBound : Claim.maximalLinearComponent)
    (sectionBound : Claim.invariantVertexSmallHeight)
    (remaining : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n →
      ∃ A₀ ≥ (1:ℝ), ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=8 ∧ singularCodim F 3 ∧
        quadricSpan F ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧ remainingEightOutputFlag F B A₀)) :
    Claim.eightVariableQuadricSpan := by
  apply eightVariableQuadricSpan_of_reduced six seven ind strong
  intro K _ _ n hn
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨a,ha,r,hr,rest⟩ := remaining K n hn
  obtain ⟨p,hp,testCount⟩ := polarBound K n a hn ha
  obtain ⟨z,hz,zeroCount⟩ := zeroOutput_projective polarBound sectionBound K n hn
  obtain ⟨b,hb,binaryCount⟩ := nonsingularOutput_projective_of_smallHeight polarBound hessianBound linearBound sectionBound K n hn
  obtain ⟨s,hs,smallCount⟩ := smallInvariantSection_projective sectionBound K n a ha
  let M := max (max r p) (max (max z b) s)
  refine ⟨M,hr.trans ((le_max_left r p).trans (le_max_left ..)),?_⟩
  intro η pos
  obtain ⟨C,hC,count⟩ := ((linearBound K n).union
    (testCount.union (zeroCount.union (binaryCount.union (smallCount.union rest))))) η pos
  refine ⟨C,hC,?_⟩
  rintro F geo B big ⟨eff,cod,quad,low,free⟩
  have bp : 0 ≤ B := by linarith
  have shrink {t : ℝ} (lower : t ≤ M) : shortFree F (t*B) := fun v hv ↦ free v
    ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans (mul_le_mul_of_nonneg_right lower bp)⟩
  obtain ⟨H,_,hd,_,_,S,A,R,width,rank,flag⟩ := flags.1 K n F geo (by omega) cod quad
  apply count F geo B big
  by_cases linear : spanCase F 4
  · exact Or.inl ⟨by omega,cod,linear⟩
  right
  by_cases polar : polarTest (geometric F) A S (baseSpace H)
  · exact Or.inl ⟨eff,quad,cod,low,shrink ((le_max_right ..).trans (le_max_left ..)),A,S,baseSpace H,R,
      flag,width,rank,Or.inl polar⟩
  by_cases radical : ∃ U : Submodule K (Vec K n), A=baseSpace U ∧ planeHeight U ≤ a*B^2 ∧ finrank K U+8-n ∈ [1,2]
  · exact Or.inl ⟨eff,quad,cod,low,shrink ((le_max_right ..).trans (le_max_left ..)),A,S,baseSpace H,R,
      flag,width,rank,Or.inr radical⟩
  right
  by_cases zero : S ≤ sectionVertexSpace (geometric F) (baseSpace H)
  · exact Or.inl ⟨eff,cod,quad,low,shrink (((le_max_left ..).trans (le_max_left ..)).trans (le_max_right ..)),
      H,A,S,R,flag,width,rank,zero⟩
  right
  by_cases binary : ∃ E, oneBinaryOutput (geometric F) E S (baseSpace H)
  · obtain ⟨E,output⟩ := binary
    exact Or.inl ⟨eff,quad,cod,low,shrink (((le_max_right ..).trans (le_max_left ..)).trans (le_max_right ..)),
      H,A,E,S,R,flag,width,rank,output⟩
  right
  by_cases small : 3 ≤ finrank K (sectionVertexSpace F H) ∧
      planeHeight (sectionVertexSpace F H) ≤ a*B^((finrank K (sectionVertexSpace F H):ℝ)/3)
  · have normal : ¬singularCodim F 1 := by
      rintro ⟨u,hu,du⟩
      obtain ⟨v,hv,dv⟩ := cod
      have equal : u=v := by exact_mod_cast hu.symm.trans hv
      omega
    exact Or.inl ⟨normal,low,shrink ((le_max_right ..).trans (le_max_right ..)),H,sectionVertexSpace F H,
      sectionVertex_invariant F H hd,small⟩
  obtain ⟨d,dim,ambient⟩ := cod
  have inc := normalFlag_fullVertexInRadical (geo.1.map (algebraMap K (Alg K))) flag (d:=d) (by omega) dim
  have bound := Submodule.finrank_mono inc
  change finrank (Alg K) (kernelSpace (geometric F)) ≤ finrank (Alg K) A at bound
  have kernel : effective (geometric F)+finrank (Alg K) (kernelSpace (geometric F))=n := by
    rw [kernelSpace,(vertex_kernel_rank _).1,Submodule.span_eq]
    exact (vertex_kernel_rank _).2
  rw [show effective (geometric F)=8 from (effective_baseChange (E:=Alg K) F).trans eff] at kernel
  have rad : finrank (Alg K) A+R=finrank (Alg K) S := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := flag
    exact h
  exact Or.inr ⟨eff,⟨d,dim,ambient⟩,quad,low,shrink ((le_max_left ..).trans (le_max_left ..)),linear,
    H,A,S,R,flag,width,rank,by omega,polar,zero,binary,radical,small⟩

end DimensionGrowth
