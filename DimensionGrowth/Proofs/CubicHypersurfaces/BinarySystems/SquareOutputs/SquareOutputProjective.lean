/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputHeightBudget
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.SmallSectionVertexProjective
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! Projective counting over the original number field for a single
nonzero square output, in all three transverse ranks of the quadric-span count in effective rank eight. -/

public noncomputable section
open Module
namespace DimensionGrowth

/-- At transverse rank at least five the polar test and the two
single-kernel cases exhaust the possibilities on the original flag. -/
theorem normalFlag_rankFive_outputAlternatives {k : Type} [Field k] [CharZero k] {n R : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (rank : 5 ≤ R) (width : finrank k S+2=finrank k H) :
    polarTest F A S H ∨ S≤sectionVertexSpace F H ∨ nonzeroSquareOutput F S H := by
  rcases normalFlag_rankFive_polarOrSquare hom flag rank width with test | ⟨_,_,_,p,ph,f,fp,_,values⟩
  · exact Or.inl test
  right
  by_cases active : ∃ s∈S, MvPolynomial.eval p (polar F s)≠0
  · exact Or.inr ⟨p,ph,f,fp,values,active⟩
  push Not at active
  exact Or.inl (fun s hs ↦ ⟨flag.2.1 hs,fun x hx ↦ (values s hs x hx).trans (by rw [active s hs,mul_zero])⟩)

theorem squareOutput_projective (polarBound : Claim.eightVariablePolarTest)
    (hessianBound : Claim.eightVariableHessian) (linearBound : Claim.maximalLinearComponent)
    (sectionBound : Claim.invariantVertexSmallHeight) (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=8 ∧ singularCodim F 3 ∧ quadricSpan F ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      ∃ (H : Submodule K (Vec K n)) (A S : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
        normalFlag (geometric F) A S (baseSpace H) R ∧ finrank (Alg K) S+3=n ∧ 3 ≤ R ∧
        nonzeroSquareOutput (geometric F) S (baseSpace H)) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨D,hD,height⟩ := squareOutput_heightAlternative hessianBound K n hn
  obtain ⟨m,hm,sectionCount⟩ := smallInvariantSection_projective sectionBound K n D hD
  obtain ⟨p,hp,polar⟩ := polarBound K n 1 hn le_rfl
  let M := max p m
  have one : 1 ≤ M := hp.trans (le_max_left ..)
  refine ⟨M,one,?_⟩
  intro η pos
  obtain ⟨C,hC,count⟩ := ((linearBound K n).union (polar.union sectionCount)) η pos
  refine ⟨C,hC,?_⟩
  rintro F geo B big ⟨eff,cod,quad,low,free,H,A,S,R,flag,dim,rlo,output⟩
  have hb : 0 ≤ B := by linarith
  have smaller {a : ℝ} (le : a ≤ M) : shortFree F (a*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i w ↦ (hx.2.2 i w).trans (mul_le_mul_of_nonneg_right le hb)⟩
  have freeB : shortFree F B := by simpa only [one_mul] using smaller one
  apply count F geo B big
  rcases height F B H A S R geo eff cod big freeB low flag dim rlo output with linear | radical | ⟨d,h⟩
  · exact Or.inl ⟨by omega,cod,linear⟩
  · obtain ⟨U,eq,bound,rank⟩ := radical
    exact Or.inr (Or.inl ⟨eff,quad,cod,low,smaller (le_max_left ..),A,S,baseSpace H,R,flag,dim,rlo,
      Or.inr ⟨U,eq,by simpa only [one_mul] using bound,rank⟩⟩)
  · have normal : ¬singularCodim F 1 := by
      rintro ⟨u,hu,du⟩
      obtain ⟨v,hv,dv⟩ := cod
      have equal : u=v := by exact_mod_cast hu.symm.trans hv
      omega
    exact Or.inr (Or.inr ⟨normal,low,smaller (le_max_right ..),H,sectionVertexSpace F H,
      sectionVertex_invariant F H (by simpa only [baseSpace_finrank] using flag.2.2.1),by omega,h⟩)

end DimensionGrowth
