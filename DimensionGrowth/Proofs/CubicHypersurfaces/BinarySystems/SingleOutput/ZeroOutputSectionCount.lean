/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.ZeroOutputSectionHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.SmallSectionVertexProjective
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! Projective points on the zero-output branch of the quadric-span count in effective rank eight in
every remaining original dimension. -/

public noncomputable section
open Module
namespace DimensionGrowth

/-- A binary section with all tangential outputs zero has the full
projective estimate over each fixed number field. The small radical
and the small section vertex are tested on the same original model. -/
theorem zeroOutput_projective (polarBound : Claim.eightVariablePolarTest)
    (sectionBound : Claim.invariantVertexSmallHeight)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=8 ∧ singularCodim F 3 ∧ quadricSpan F ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      ∃ (H : Submodule K (Vec K n)) (A S : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
        normalFlag (geometric F) A S (baseSpace H) R ∧ finrank (Alg K) S+3=n ∧ 3 ≤ R ∧
        S ≤ sectionVertexSpace (geometric F) (baseSpace H)) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨D,hD,height⟩ := zeroOutput_heightAlternative K n hn
  obtain ⟨m,hm,sectionCount⟩ := smallInvariantSection_projective sectionBound K n D hD
  obtain ⟨p,hp,polar⟩ := polarBound K n 1 hn le_rfl
  let M := max p m
  refine ⟨M,hp.trans (le_max_left ..),?_⟩
  intro η pos
  obtain ⟨C,hC,count⟩ := (polar.union sectionCount) η pos
  refine ⟨C,hC,?_⟩
  rintro F geo B big ⟨eff,cod,quad,low,free,H,A,S,R,flag,dim,rank,zero⟩
  have hb : 1 ≤ B := by linarith
  have smaller {a : ℝ} (le : a ≤ M) : shortFree F (a*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i w ↦ (hx.2.2 i w).trans (mul_le_mul_of_nonneg_right le (zero_le_one.trans hb))⟩
  apply count F geo B big
  rcases height F B H A S R geo eff cod hb low flag dim rank zero with ⟨U,e,ht,r⟩ | ⟨d,ht⟩
  · exact Or.inl ⟨eff,quad,cod,low,smaller (le_max_left ..),A,S,baseSpace H,R,flag,dim,rank,
      Or.inr ⟨U,e,by simpa only [one_mul] using ht,r⟩⟩
  · have normal : ¬singularCodim F 1 := by
      rintro ⟨u,hu,du⟩
      obtain ⟨v,hv,dv⟩ := cod
      have same : u=v := by exact_mod_cast hu.symm.trans hv
      omega
    exact Or.inr ⟨normal,low,smaller (le_max_right ..),H,sectionVertexSpace F H,
      sectionVertex_invariant F H (by simpa only [baseSpace_finrank] using flag.2.2.1),by omega,ht⟩

end DimensionGrowth
