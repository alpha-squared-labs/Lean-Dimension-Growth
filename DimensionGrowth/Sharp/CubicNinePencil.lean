/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoPencil
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanInduction
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.LargeCodimensionTwoSpan
public import DimensionGrowth.Sharp.SevenPencils
public import DimensionGrowth.Sharp.StableInduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneSpanQuotient
import DimensionGrowth.Results
import Mathlib.Tactic

/-! Exact endpoint. Adapted from LargeCodimensionTwoSpan. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth
open SharpPencil SharpHeavy

def Claim.cubicNinePencil : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 9 ≤ n →
    sharp K n (fun F _ ↦ effective F=9 ∧ singularCodim F 3 ∧ spanCase F 2)

theorem Result.cubicNinePencil : Claim.cubicNinePencil := by
  intro K _ _
  let P := fun n (F : Poly K n) ↦ effective F=9 ∧ singularCodim F 3 ∧ spanCase F 2
  refine SharpFamily.induction K P ?_ ?_
  · rintro n m F G L sur geo eq ⟨rank,cod,q⟩
    exact ⟨(surjectiveQuotient_effective L sur eq).symm.trans rank,
      ((surjectiveQuotient_singularGeometry L sur geo eq).1 3).mp cod,
      (surjectiveQuotient_spanCase L sur eq 2).mp q⟩
  intro n hn
  obtain ⟨a,ha,ordinary⟩ := RegularPencil.seven_shortFree_of_nonopposite
    (ordinaryTable projectScalarStrata pencilRows) K n hn
  obtain ⟨b,_,radical⟩ := regularBox K n hn
  obtain ⟨c,_,moving⟩ := movingBox K n hn
  let M := max a (max b c)
  refine ⟨M,ha.trans (le_max_left ..),?_⟩
  obtain ⟨u,hu,count⟩ := join ordinary (join radical moving)
  refine ⟨u,hu,?_⟩
  rintro F geo B big ⟨⟨rank,cod,span⟩,_,low,free⟩
  have shrink {r : ℝ} (le : r ≤ M) : shortFree F (r*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right le (by linarith))⟩
  apply count F geo B big
  obtain ⟨m,Q,width,model,rk,_⟩ := codimensionTwoSpan_pencilCase quadraticIdealOfSpan geo cod span
  obtain rfl : m = 7 := by omega
  by_cases reg : Q.regularModRadical
  · rcases regularRadical_pencilCases (F:=F) (m:=7) ⟨Q,width,model,rk,reg⟩ with h|h
    · exact Or.inl ⟨h,low,shrink (le_max_left ..)⟩
    · exact Or.inr (Or.inl ⟨h,low,shrink ((le_max_left ..).trans (le_max_right ..))⟩)
  exact Or.inr (Or.inr ⟨⟨Q,width,model,rk,reg⟩,low,shrink ((le_max_right ..).trans (le_max_right ..))⟩)

end DimensionGrowth
