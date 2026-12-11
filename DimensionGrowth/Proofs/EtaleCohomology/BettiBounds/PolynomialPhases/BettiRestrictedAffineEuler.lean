/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionCoefficientTrace
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiArithmeticCompactRow
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiRestrictedCoefficientRank
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionChartDimension

/-! The Euler characteristic bound on affine space for the dyadic sheaf
of the original coefficient character restricted to scalars. All compact
groups and Frobenius endomorphisms in the row belong to this sheaf. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.Frobenius
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {M : Type} [Field M] [Fintype M] [Algebra k M]
    (B : BigEtaleSite.{0})
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (2 ^ (n + 1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2 ^ (n + 1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{1} (ZMod (2 ^ (n + 1))))]
    {d : ℕ} (x : GeometricPoint (Spec (.of (Poly M d))))
    (j : CompactificationOf (Over.mk (Spec.algebraMap M (Poly M d))))
    (p a : ℕ) [Fact p.Prime] [CharP M p] (card : Fintype.card M = p ^ a) (aux : 2 ≠ p)
local notation "K" => characterCoefficientField ι ψ
local notation "U" => B.obj (Spec (.of (Poly M d))) (schemeSizeBelow_spec_mvPolynomial M B (Fin d))
local notation "π" => Spec.algebraMap M (Poly M d)
local notation "χ" => (coefficientCharacter ι ψ).compAddMonoidHom (Algebra.trace k M).toAddMonoidHom
local notation "F" f:arg => LAdicSheaf.representationSheaf B (U) x (restrictedPhaseRepresentation 2 f (χ) x)
  (restrictedPhaseRepresentation_continuous 2 f (χ) x)
local instance : LocallyOfFiniteType (Spec.algebraMap M (Poly M d)) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
local instance : IsNoetherian (B.obj (Spec (.of (Poly M d))) (schemeSizeBelow_spec_mvPolynomial M B (Fin d))).obj :=
  inferInstanceAs (IsNoetherian (Spec (.of (Poly M d))))

def restrictedAffineRow (f : Poly M d) := arithmeticCompactRow B (U) 2 (π) j p a card aux (F f)
local notation "R" f:arg => restrictedAffineRow ι ψ B x j p a card aux f
local notation "emb" => ι.comp (algebraMap ℚ_[2] Coeff)

theorem restrictedAffineRow_trace (f : Poly M d) (n : ℕ) :
    (R f).trace (emb) (2*d) (n+1) = restrictedSectionTrace ι ψ f none (n+1) := by
  have dim : topologicalKrullDim (U).obj ≤ d := by
    change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin d) M)) ≤ d
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin]
  rw [restrictedAffineRow,arithmeticCompactRow_trace _ _ _ _ _ _ _ _ _ _ (emb) d dim]
  obtain rfl : p = ringChar M := (ringChar.eq M p).symm
  let E := FiniteField.Extension M (ringChar M) (n+1)
  let := Fintype.ofFinite E
  have rank : Module.finrank M E = n+1 := FiniteField.finrank_extension M (ringChar M) _
  have tr := restrictedPhase_alternatingTrace 2 f (χ) x B (schemeSizeBelow_spec_mvPolynomial M B (Fin d))
    j (ringChar M) a card aux E
  rw [← finsum_comp_equiv (affineCoordinateEvaluation M E d), finsum_eq_sum_of_fintype,rank] at tr
  rw [← tr]
  simp only [restrictedSectionTrace, Finset.sum_apply, affineExtensionTrace]
  exact (by simpa [MvPolynomial.aeval_def,affineCoordinateEvaluation] using
    (restrictedSection_fieldSum ι ψ E f none).symm)

theorem restrictedAffineRow_euler (nt : ψ ≠ 1) (odd : ringChar M ≠ 2) (hd : 0 < d)
    (f : Poly M d) (D : ℕ) (large : D*2 < ringChar M) (deg : f.totalDegree ≤ D) :
    (sectionEuler (R f).rank (2*d)).natAbs ≤ Module.finrank ℚ_[2] (K) * (2*(D*2+1))^d :=
  (R f).euler_le_of_trace (emb) _ _ _ (restrictedSection_degree ι ψ nt odd hd f none D large deg)
    (restrictedAffineRow_trace ι ψ B x j p a card aux f)

def affineCharacterCompactRank (f : Poly M d) (i : ℤ) : ℕ :=
  restrictedPhase_coefficientRank 2 f (χ) x B (schemeSizeBelow_spec_mvPolynomial M B (Fin d)) j i

include aux card in
/-- The bound on the coefficient-field Euler characteristic is independent
of both the degree of the coefficient field and the finite field of definition. -/
theorem affineCharacterCompactRank_euler (nt : ψ ≠ 1) (odd : ringChar M ≠ 2) (hd : 0 < d)
    (f : Poly M d) (D : ℕ) (large : D*2 < ringChar M) (deg : f.totalDegree ≤ D) :
    (sectionEuler (fun i ↦ affineCharacterCompactRank ι ψ B x j f i) (2*d)).natAbs ≤ (2*(D*2+1))^d := by
  let h := Module.finrank ℚ_[2] (K)
  have scaled (i : ℕ) : (R f).rank i = h * affineCharacterCompactRank ι ψ B x j f i :=
    restrictedPhase_finrank 2 f (χ) x B _ j i
  have eq : sectionEuler (R f).rank (2*d) =
      (h:ℤ) * sectionEuler (fun i ↦ affineCharacterCompactRank ι ψ B x j f i) (2*d) := by
    simp only [sectionEuler,scaled,Nat.cast_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have bound := restrictedAffineRow_euler ι ψ B x j p a card aux nt odd hd f D large deg
  rw [eq,Int.natAbs_mul,Int.natAbs_natCast] at bound
  exact Nat.le_of_mul_le_mul_left bound (show 0 < h from Module.finrank_pos)

end DimensionGrowth.BettiPhaseGraph
