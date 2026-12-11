/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoShortSection
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.SmallSectionVertexProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimensionInduction

/-! The count in singular codimension two in the original projective height over an arbitrary
fixed number field. Short vertex quotients preserve singular codimension
two. The coefficient cutoff, linear component, and small section vertex
are used before the induction at each original ambient dimension. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem codimTwo_shortFreeCount (hilbert : Claim.quadraticIdealOfSpan)
    (small : Claim.basesThroughFive)
    (linear : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      withEpsilon K n (fun F _ ↦ withNormal F 3 (fun f _ ↦ 5 ≤ f)))
    (sectionBound : Claim.invariantVertexSmallHeight) (strong : Claim.strongCoefficientCutoff)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n) :
    ∃ M≥(1:ℝ), withEpsilon K n (fun F B ↦ singularCodim F 2 ∧ shortFree F (M*B)) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨D,hd,height⟩ := codimTwoFlag_shortSectionHeight K n hn
  obtain ⟨M,hm,points⟩ := smallInvariantSection_projective sectionBound K n D hd
  refine ⟨M,hm,?_⟩
  intro ε pos
  obtain ⟨c,hc,estimate⟩ := ((strong K n).union ((small K n).union ((linear K n).union points))) ε pos
  refine ⟨c,hc,?_⟩
  rintro F geo B big ⟨cod,free⟩
  apply estimate F geo B big
  by_cases high : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,high⟩
  have low := le_of_not_ge high
  rcases codimTwo_descendedCases hilbert geo cod with base | normals | ⟨H,_,Z,A,R,_,_,_,_,width,rk,flag⟩
  · exact Or.inr (Or.inl base)
  · exact Or.inr (Or.inr (Or.inl normals))
  by_cases base : effective F≤7
  · exact Or.inr (Or.inl base)
  have noShort : shortFree F B := fun v hv ↦ free v ⟨hv.1,hv.2.1,
    fun i w ↦ (hv.2.2 i w).trans (le_mul_of_one_le_left (by linarith) hm)⟩
  obtain ⟨E,inv,large,bound⟩ := height F B H A _ R geo (by omega) (by linarith) noShort low flag width rk
  have normal : ¬singularCodim F 1 := by
    rintro ⟨b,dimB,nb⟩
    obtain ⟨a,dimA,na⟩ := cod
    have eq : a=b := by exact_mod_cast dimA.symm.trans dimB
    omega
  exact Or.inr (Or.inr (Or.inr ⟨normal,low,free,H,E,inv,by omega,bound⟩))

/-- The linear-component branch of `Claim.codimensionTwo` uses only the estimate with
epsilon for at least five independent ternary normal quadrics. -/
theorem codimensionTwo_of_normalCounts (hilbert : Claim.quadraticIdealOfSpan)
    (low : Claim.lowDimensionalCubics) (small : Claim.basesThroughFive)
    (linear : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      withEpsilon K n (fun F _ ↦ withNormal F 3 (fun f _ ↦ 5 ≤ f)))
    (sectionBound : Claim.invariantVertexSmallHeight) (strong : Claim.strongCoefficientCutoff)
    (ind : Claim.fixedFamilyInduction) : Claim.codimensionTwo := by
  intro K _ _ n
  exact singularCodimension_of_shortFree low small ind K 2 n
    (codimTwo_shortFreeCount hilbert small linear sectionBound strong K)

/-- The direct inference of `Claim.codimensionTwo`. Each height constant precedes the
cubic. The induction on the vertex allows every effective quotient,
including a six-dimensional base in ten or more original coordinates. -/
theorem codimensionTwo_of_shortSections (hilbert : Claim.quadraticIdealOfSpan)
    (low : Claim.lowDimensionalCubics) (small : Claim.basesThroughFive)
    (linear : Claim.ternaryQuadricsOrRankOneSection) (sectionBound : Claim.invariantVertexSmallHeight)
    (strong : Claim.strongCoefficientCutoff) (ind : Claim.fixedFamilyInduction) : Claim.codimensionTwo :=
  codimensionTwo_of_normalCounts hilbert low small
    (fun K _ _ n ↦ (linear K n).withEpsilon.monoFamily (fun _ _ _ normals ↦ Or.inr normals))
    sectionBound strong ind

end DimensionGrowth
