/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiArithmeticCurveRank
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedArithmeticTrace
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth

/-! Uniform sums of compact ranks on the affine line, including the absolute
degreewise difference between the two rows of the square-coordinate cover. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k M : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    [Field M] [Fintype M] [Algebra k M]
    (B : BigEtaleSite.{0})
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (2 ^ (n + 1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2 ^ (n + 1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{1} (ZMod (2 ^ (n + 1))))]
    (x : GeometricPoint (Spec (.of (Poly M 1))))
    (j : CompactificationOf (Over.mk (Spec.algebraMap M (Poly M 1))))
local notation "U" => B.obj (Spec (.of (Poly M 1))) (schemeSizeBelow_spec_mvPolynomial M B (Fin 1))
local notation "π" => Spec.algebraMap M (Poly M 1)
local notation "Ω" => AlgebraicClosure M
local notation "K" => characterCoefficientField ι ψ
local notation "χ" => (coefficientCharacter ι ψ).compAddMonoidHom (Algebra.trace k M).toAddMonoidHom

local notation "r" f:arg => affineCharacterCompactRank ι ψ B x j f

/-- Only the two degrees 1 and 2 contribute on the affine line. -/
theorem affineCharacterCompactRank_curveSupport (f : Poly M 1) (i : ℤ) (one : i ≠ 1) (two : i ≠ 2) :
    (r f) i = 0 := by
  by_cases z : i = 0
  · subst i
    exact affineCharacterCompactRank_curveZero ι ψ B x j f
  have : SmoothOfRelativeDimension 1 (π) := smoothOfRelativeDimension_specMap_C M 1
  have : IsNoetherian (U).obj := inferInstanceAs (IsNoetherian (Spec (.of (Poly M 1))))
  let τ := restrictedPhaseRepresentation 2 f (χ) x
  let F := LAdicSheaf.representationSheaf B (U) x τ (restrictedPhaseRepresentation_continuous 2 f (χ) x)
  have : Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B (U) 2 (π) j (Ω) F i) := by
    by_cases neg : i < 0
    · exact ModuleCat.subsingleton_of_isZero
        (LAdicSheaf.isZero_rationalGeometricCompactlySupportedCohomology_of_neg B (U) 2 (π) j (Ω) F i neg)
    · exact LAdicSheaf.subsingleton_rationalGeometricCompactlySupportedCohomology_of_two_lt
        B (U) 2 (π) j (Ω) F i (by omega)
  have eq := restrictedPhase_finrank 2 f (χ) x B (schemeSizeBelow_spec_mvPolynomial M B (Fin 1)) j i
  rw [Module.finrank_zero_of_subsingleton] at eq
  exact (Nat.mul_eq_zero.mp eq.symm).resolve_left Module.finrank_pos.ne'

private theorem curveEuler (f : Poly M 1) :
    sectionEuler (fun i ↦ (r f) (i:ℤ)) 2 = ((r f) 2:ℤ) - (r f) 1 := by
  simp [sectionEuler,Finset.sum_range_succ,affineCharacterCompactRank_curveZero]
  abel

private theorem curveSum (s : ℤ → ℤ) (C : ℕ) (off : ∀ i, i ≠ 1 → i ≠ 2 → s i = 0)
    (top : (s 2).natAbs ≤ 1) (euler : (s 2 - s 1).natAbs ≤ C) (ds : Finset ℤ) :
    ∑ i ∈ ds, (s i).natAbs ≤ C + 2 := by
  let support : Finset ℤ := {1,2}
  have restrict : ∑ i ∈ ds ∩ support, (s i).natAbs = ∑ i ∈ ds, (s i).natAbs := by
    refine Finset.sum_subset Finset.inter_subset_left (fun i hi outside ↦ ?_)
    have h : i ∉ support := fun mem ↦ outside (Finset.mem_inter.mpr ⟨hi,mem⟩)
    simp only [support, Finset.mem_insert, Finset.mem_singleton, not_or] at h
    simp [off i h.1 h.2]
  have sub : ∑ i ∈ ds ∩ support, (s i).natAbs ≤ ∑ i ∈ support, (s i).natAbs :=
    Finset.sum_le_sum_of_subset Finset.inter_subset_right
  rw [restrict] at sub
  have first := Int.natAbs_add_le (-(s 2 - s 1)) (s 2)
  rw [show -(s 2 - s 1) + s 2 = s 1 by abel, Int.natAbs_neg] at first
  have pair : ∑ i ∈ support, (s i).natAbs = (s 1).natAbs + (s 2).natAbs := by simp [support]
  omega

/-- An unconditional sum of the actual compact ranks over the coefficient field
on an arithmetic affine-line section, for every compactification and base point. -/
theorem affineCharacterCompactRank_curveSum (nt : ψ ≠ 1) (odd : ringChar M ≠ 2)
    (f : Poly M 1) (D : ℕ) (large : D*2 < ringChar M) (deg : f.totalDegree ≤ D) (ds : Finset ℤ) :
    ∑ i ∈ ds, (r f) i ≤ 2*(D*2+1)+2 := by
  let : Fact (ringChar M).Prime := ⟨CharP.char_is_prime M _⟩
  obtain ⟨a,_,card⟩ := FiniteField.card M (ringChar M)
  have e := affineCharacterCompactRank_euler ι ψ B x j _ a card odd.symm nt odd (by decide) f D large deg
  rw [show 2*1=2 by decide, curveEuler,pow_one] at e
  exact curveSum (fun i ↦ ((r f) i : ℤ)) _ (fun i h₁ h₂ ↦ by
    rw [affineCharacterCompactRank_curveSupport ι ψ B x j f i h₁ h₂]; rfl)
    (affineCharacterCompactRank_curveTop ι ψ B x j odd f) e ds

/-- The total absolute difference between the compact ranks of the square
pullback and the original curve has the same uniform bound. -/
theorem squareCoordinate_compactRank_curveSumDifference (nt : ψ ≠ 1) (odd : ringChar M ≠ 2)
    (v : Fin 1) (f : Poly M 1) (D : ℕ) (large : D*2 < ringChar M) (deg : f.totalDegree ≤ D)
    (ds : Finset ℤ) : ∑ i ∈ ds, (((r (squareCoordinate v f)) i:ℤ) - (r f) i).natAbs ≤ 2*(D*2+1)+2 := by
  let : Fact (ringChar M).Prime := ⟨CharP.char_is_prime M _⟩
  obtain ⟨a,_,card⟩ := FiniteField.card M (ringChar M)
  have e := squareCoordinate_compactEuler_difference ι ψ B x j _ a card odd.symm nt odd (by decide) v f D large deg
  rw [show 2*1=2 by decide, curveEuler, curveEuler,pow_one] at e
  apply curveSum _ _ _ _ _ ds
  · intro i h₁ h₂
    simp only [affineCharacterCompactRank_curveSupport ι ψ B x j _ i h₁ h₂, sub_self]
  · have top := affineCharacterCompactRank_curveTop ι ψ B x j odd f
    have sq := affineCharacterCompactRank_curveTop ι ψ B x j odd (squareCoordinate v f)
    rw [← Nat.cast_le (α:=ℤ), Int.natCast_natAbs, abs_le]
    omega
  · convert e using 2
    abel

end DimensionGrowth.BettiPhaseGraph
