/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierPeriodicDeckRank
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveRationalTateTrace
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.JacobianDimension

/-! Actual genus and residual deck multiplicities on the Jacobian of a
smooth proper geometric curve, including a wild geometric deck action. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Curves
open CurveGraph Stacks.AbelianGroup Module
open scoped CategoryTheory.MonObj TensorProduct
namespace DimensionGrowth.Fourier
set_option quotPrecheck false
variable {K : Type} [Field K] [IsAlgClosed K] {C : Scheme.{0}}
    (f : C ⟶ Spec (.of K)) [IsCurve K f] [Smooth f] [IsProper f] (t : topologicalKrullDim C ≤ 1)
local notation "J" => picardDegreeZero K f t

/-- The integral lattice itself has the expected geometric rank. -/
theorem jacobianTateRank_genus (ℓ : ℕ) [Fact ℓ.Prime] (unit : IsUnit (ℓ : K)) :
    finrank ℤ_[ℓ] (tateModule (J) ℓ) = 2 * genus f := by
  obtain ⟨A,_,_,e,dim⟩ := Stacks.Zeta.exists_jacobian_data_abelianVarietyDimension_eq_genus f t
  apply finrank_tateModule (picardDegreeZero_divisible f t unit)
  intro n
  rw [←dim]
  exact ⟨(torsionAddEquiv e _).symm.trans (Stacks.Groupoids.nonempty_torsionBy_pow_addEquiv A ℓ unit n).some⟩

/-- On a smooth proper curve every primitive residual deck character of an
odd prime period satisfies the rank relation on the actual binary Tate fibre. -/
theorem curveDeckEigenspaceRanks (h₂ : IsUnit (2 : K)) (φ : C ⟶ C) (w : φ ≫ f = f)
    {p : ℕ} [hp : Fact p.Prime] (odd : Odd p) (order : (CategoryTheory.End.of φ)^p = 1)
    {S : Type} [Field S] [Finite S] [CharP S 2] [Algebra ℤ_[2] S] {ζ : S} (prim : IsPrimitiveRoot ζ p) :
    let T := (tateModuleMap 2 (picardDegreeZeroPullback f t φ w)).baseChange S
    2 * genus f = finrank S (Module.End.eigenspace T 1) + (p-1)*finrank S (Module.End.eigenspace T ζ) := by
  obtain ⟨free,finite⟩ := module_free_finite_tateModule_picardDegreeZero f t 2 h₂
  obtain ⟨q,tr⟩ := exists_rationalJacobianTrace f t φ w
  have h := periodicBinaryDeckRank odd _ (jacobianTateMap_pow_eq_one f t φ w 2 order)
    q (tr 2 h₂) prim
  rwa [Module.finrank_baseChange,jacobianTateRank_genus f t 2 h₂] at h

end DimensionGrowth.Fourier
