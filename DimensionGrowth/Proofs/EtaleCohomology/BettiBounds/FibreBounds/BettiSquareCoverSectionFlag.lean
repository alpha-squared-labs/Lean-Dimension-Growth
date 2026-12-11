/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiArithmeticSectionFlag
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedArithmeticTrace

/-! On a section with marked coordinate v the signed summand is measured
by comparing the compact ranks for f and for the substitution xᵥ ↦ xᵥ².
The signed Euler bound and the two endpoints follow from these actual rows. -/
@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "B" => parameterSite
local instance (n : ℕ) (S T : (B).Scheme) (g : T ⟶ S) :
    ((AlgebraicGeometry.smallEtaleBaseChange (B) g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (2^(n+1))))
      (SmallEtale.topology (B) S.obj S.property) (SmallEtale.topology (B) T.obj T.property)).IsRightAdjoint :=
  SmallEtale.isRightAdjointPushforward_moduleCat_siteUniverse _ _ _
local instance (n : ℕ) (T : (B).Scheme) (V : SmallEtale (B) T.obj T.property) :
    HasWeakSheafify ((SmallEtale.topology (B) T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1)))) :=
  SmallEtale.hasWeakSheafifyOver_moduleCat_siteUniverse _ _ _ _

variable {k M : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    [Field M] [Fintype M] [Algebra k M] {d : ℕ}

/-- The difference of the two arithmetic Euler characteristics equals the Euler
characteristic of a signed summand when ranks split in each relevant degree. -/
theorem squareSectionRank_euler (nt : ψ ≠ 1) (odd : ringChar M ≠ 2) (hd : 0 < d)
    (v : Fin d) (f : Poly M d) (D : ℕ) (large : D*2 < ringChar M) (deg : f.totalDegree ≤ D)
    (s : ℕ → ℕ) (split : ∀ i ≤ 2*d, sectionPhaseRank ι ψ (squareCoordinate v f) i =
      sectionPhaseRank ι ψ f i + s i) :
    (sectionEuler s (2*d)).natAbs ≤ (2*(D*2+1))^d := by
  have eq : sectionEuler (sectionPhaseRank ι ψ (squareCoordinate v f)) (2*d) =
      sectionEuler (sectionPhaseRank ι ψ f) (2*d) + sectionEuler s (2*d) := by
    unfold sectionEuler
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [split i (by simpa using Finset.mem_range.mp hi), Nat.cast_add, mul_add]
  let : Fact (ringChar M).Prime := ⟨CharP.char_is_prime M _⟩
  obtain ⟨a,_,card⟩ := FiniteField.card M (ringChar M)
  have bd := squareCoordinate_compactEuler_difference ι ψ (B)
    (parameterBasepoint M (MvPolynomial.eval (fun _ : Fin d ↦ (0:M)))) (affineCompactification M d)
    _ a card odd.symm nt odd hd v f D large deg
  change (sectionEuler (sectionPhaseRank ι ψ (squareCoordinate v f)) (2*d) -
    sectionEuler (sectionPhaseRank ι ψ f) (2*d)).natAbs ≤ _ at bd
  simpa only [eq, add_sub_cancel_left] using bd

variable (L : Type) [Field L] [Algebra k L] [Algebra L (Alg k)]

/-- For each descended graph the unsigned compact row and the signed summand
split the compact rank on the square cover. Weak Lefschetz compares successive
ordinary rows. Complementary degrees identify them with the signed summands. -/
structure SignedSquareSectionRestrictions (N D : ℕ) (compact : ℤ → ℕ) where
  rank : ℕ → ℕ → ℕ
  top : ∀ i ≤ N, compact (2*(N:ℤ)-i) = rank N i
  restriction : ∀ d, 0 < d → d < N → ∀ i ≤ d, rank (d+1) i ≤ rank d i
  sectionRanks (d : ℕ) : 0 < d → d ≤ N →
    ∃ (M : IntermediateField L (Alg k)) (_ : FiniteDimensional L M) (_ : Fintype M)
      (P : AffineFlagPhase M d (N-d)) (v : Fin d) (s : ℕ → ℕ),
        P.phase.totalDegree ≤ D ∧ P.marked = some v ∧
        letI := ((algebraMap L M).comp (algebraMap k L)).toAlgebra
        (∀ i ≤ 2*d, sectionPhaseRank ι ψ (squareCoordinate v P.restricted) i =
          sectionPhaseRank ι ψ P.restricted i + s i) ∧
        (∀ i, 0 < i → i < d → s i = 0) ∧ ∀ i ≤ d, rank d i = s (2*d-i)

theorem SignedSquareSectionRestrictions.bound {N D : ℕ} {compact : ℤ → ℕ}
    (F : SignedSquareSectionRestrictions ι ψ L N D compact) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (large : D*2 < ringChar k) (pos : 0 < N)
    (amplitude : ∀ q : ℤ, q < N ∨ 2*(N:ℤ) < q → compact q = 0) (ds : Finset ℤ) :
    ∑ q ∈ ds, compact q ≤ 3*(2*(D*2+1))^N := by
  have curve : F.rank 1 0 ≤ 1 := by
    obtain ⟨M,fd,ft,P,v,s,_,_,split,_,dual⟩ := F.sectionRanks 1 (by decide) pos
    let := ((algebraMap L M).comp (algebraMap k L)).toAlgebra
    have top : sectionPhaseRank ι ψ (squareCoordinate v P.restricted) 2 ≤ 1 :=
      affineCharacterCompactRank_curveTop ι ψ (B) _ _ ((Algebra.ringChar_eq k M) ▸ odd) _
    rw [split 2 (by decide)] at top
    rw [dual 0 (by decide)]
    exact (Nat.le_add_left _ _).trans top
  apply sectionCompactSum_of_eulerBounds N _ F.rank compact (by omega) pos amplitude F.top curve F.restriction _ ds
  intro d hd le
  obtain ⟨M,fd,ft,P,v,s,deg,_,split,low,dual⟩ := F.sectionRanks d hd le
  let := ((algebraMap L M).comp (algebraMap k L)).toAlgebra
  have char := Algebra.ringChar_eq k M
  have vanish (i : ℕ) (hi : i < d) : s i = 0 := by
    obtain rfl | hi' := Nat.eq_zero_or_pos i
    · have z (g : Poly M d) : sectionPhaseRank ι ψ g 0 = 0 :=
        affineCharacterCompactRank_zero ι ψ (B) _ _ hd g
      simpa only [z, zero_add, eq_comm] using split 0 (Nat.zero_le _)
    · exact low i hi' hi
  rw [sectionEuler_complement d (F.rank d) _ vanish dual]
  exact squareSectionRank_euler ι ψ nt (char ▸ odd) hd v P.restricted D (char ▸ large)
    (P.restricted_degree.trans deg) s split

end DimensionGrowth.BettiPhaseGraph
