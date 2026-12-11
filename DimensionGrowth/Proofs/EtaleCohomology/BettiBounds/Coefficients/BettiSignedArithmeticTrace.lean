/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiRestrictedAffineEuler
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiQuadraticCoordinateCover

/-! The square-coordinate finite cover realizes signed arithmetic traces as
the difference of two compact Frobenius traces. The resulting virtual Euler
characteristic is measured over the original coefficient field. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.Frobenius Polynomial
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
local notation "R" f:arg => restrictedAffineRow ι ψ B x j p a card aux f
local notation "emb" => ι.comp (algebraMap ℚ_[2] Coeff)

theorem restrictedSectionTrace_squareCoordinate (odd : ringChar M ≠ 2) (v : Fin d) (f : Poly M d) :
    restrictedSectionTrace ι ψ f (some v) =
      restrictedSectionTrace ι ψ (squareCoordinate v f) none - restrictedSectionTrace ι ψ f none := by
  unfold restrictedSectionTrace
  simp_rw [squareCoordinate_extensionTrace _ odd v f]
  rw [Finset.sum_sub_distrib]

theorem signedSectionTrace_eq_compactTraceDifference (odd : ringChar M ≠ 2) (v : Fin d)
    (f : Poly M d) (n : ℕ) :
    restrictedSectionTrace ι ψ f (some v) (n+1) =
      (R (squareCoordinate v f)).trace (emb) (2*d) (n+1) - (R f).trace (emb) (2*d) (n+1) := by
  rw [restrictedSectionTrace_squareCoordinate ι ψ odd, Pi.sub_apply,
    restrictedAffineRow_trace, restrictedAffineRow_trace]

private theorem rowEuler_eq_degree {E : Type} [Field E] (row : SectionFrobeniusRow E) (e : E →+* ℂ)
    (N : ℕ) {S : ℕ → ℂ} {P Q : ℂ[X]} (rat : HasRationalPhaseL S P Q)
    (tr : ∀ n, row.trace e N (n+1) = S (n+1)) :
    sectionEuler row.rank N = (Q.natDegree : ℤ) - P.natDegree := by
  let := row.finite
  have eq := sectionEuler_eq_neg_lFunctionDegree e (fun i ↦ ↥(row.group i)) row.frobenius N P Q rat.1 rat.2.1
    (fun n ↦ (tr n).trans (rat.trace n))
  have nz (T : ℂ[X]) (unit : T.coeff 0 = 1) : algebraMap ℂ[X] (RatFunc ℂ) T ≠ 0 := by
    intro h
    have z : T = 0 := IsFractionRing.injective ℂ[X] (RatFunc ℂ) (h.trans (map_zero _).symm)
    simp [z] at unit
  change sectionEuler (fun i ↦ Module.finrank E (row.group i)) N = _
  simpa only [SectionFrobeniusRow.rank, RatFunc.intDegree_div (nz P rat.1) (nz Q rat.2.1), RatFunc.intDegree_polynomial, neg_sub]
    using eq

include aux card in
/-- In the square-coordinate transfer the two actual Euler characteristics
have a difference bounded independently of the dyadic coefficient degree. -/
theorem squareCoordinate_compactEuler_difference (nt : ψ ≠ 1) (odd : ringChar M ≠ 2) (hd : 0 < d)
    (v : Fin d) (f : Poly M d) (D : ℕ) (large : D*2 < ringChar M) (deg : f.totalDegree ≤ D) :
    (sectionEuler (fun i ↦ affineCharacterCompactRank ι ψ B x j (squareCoordinate v f) i) (2*d) -
      sectionEuler (fun i ↦ affineCharacterCompactRank ι ψ B x j f i) (2*d)).natAbs ≤ (2*(D*2+1))^d := by
  obtain ⟨P,Q,sign,cut⟩ := restrictedSection_degree ι ψ nt odd hd f (some v) D large deg
  obtain ⟨A,C,base,_⟩ := restrictedSection_degree ι ψ nt odd hd f none D large deg
  have sq := rowEuler_eq_degree (R (squareCoordinate v f)) (emb) (2*d) (sign.add base) (by
    intro n
    change _ = restrictedSectionTrace ι ψ f (some v) (n+1) + restrictedSectionTrace ι ψ f none (n+1)
    rw [signedSectionTrace_eq_compactTraceDifference ι ψ B x j p a card aux odd,
      restrictedAffineRow_trace ι ψ B x j p a card aux f]
    abel)
  have plain := rowEuler_eq_degree (R f) (emb) (2*d) base (restrictedAffineRow_trace ι ψ B x j p a card aux f)
  have nz (T : ℂ[X]) (unit : T.coeff 0 = 1) : T ≠ 0 := by rintro rfl; simp at unit
  rw [natDegree_mul (nz Q sign.2.1) (nz C base.2.1), natDegree_mul (nz P sign.1) (nz A base.1)] at sq
  push_cast at sq
  let degree := Module.finrank ℚ_[2] (K)
  have scale (g : Poly M d) : sectionEuler (R g).rank (2*d) =
      (degree:ℤ) * sectionEuler (fun i ↦ affineCharacterCompactRank ι ψ B x j g i) (2*d) := by
    have rank (i : ℕ) : (R g).rank i = degree * affineCharacterCompactRank ι ψ B x j g i :=
      restrictedPhase_finrank 2 g _ x B _ j i
    simp only [sectionEuler,rank,Nat.cast_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [scale] at sq plain
  have delta : (degree:ℤ) * (sectionEuler (fun i ↦ affineCharacterCompactRank ι ψ B x j (squareCoordinate v f) i) (2*d) -
      sectionEuler (fun i ↦ affineCharacterCompactRank ι ψ B x j f i) (2*d)) = -((P.natDegree : ℤ) - Q.natDegree) := by
    linear_combination sq - plain
  have bound := (congrArg Int.natAbs delta).le.trans (by simpa only [Int.natAbs_neg] using cut)
  rw [Int.natAbs_mul, Int.natAbs_natCast] at bound
  exact Nat.le_of_mul_le_mul_left bound (show 0 < degree from Module.finrank_pos)

end DimensionGrowth.BettiPhaseGraph
