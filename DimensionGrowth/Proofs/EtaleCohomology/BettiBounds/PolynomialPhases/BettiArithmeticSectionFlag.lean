/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiArithmeticCurveRank
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineArithmeticVanishing
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineFlagCoordinates
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseGeometricInputs

/-! On unsigned sections the arithmetic cohomology supplies the Euler
characteristic, vanishing of compact sections and the top curve rank.
The flag compares ordinary restrictions with the compact groups in
complementary degrees on the original chart and its sections. -/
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
local notation "x" => parameterBasepoint M (MvPolynomial.eval (fun _ : Fin d ↦ (0:M)))
local notation "j" => affineCompactification M d

def sectionPhaseRank (f : Poly M d) (i : ℕ) : ℕ := affineCharacterCompactRank ι ψ (B) (x) (j) f i

theorem sectionPhaseRank_euler (nt : ψ ≠ 1) (odd : ringChar M ≠ 2) (hd : 0 < d)
    (f : Poly M d) (D : ℕ) (large : D*2 < ringChar M) (deg : f.totalDegree ≤ D) :
    (sectionEuler (sectionPhaseRank ι ψ f) (2*d)).natAbs ≤ (2*(D*2+1))^d := by
  let : Fact (ringChar M).Prime := ⟨CharP.char_is_prime M _⟩
  obtain ⟨a,_,card⟩ := FiniteField.card M (ringChar M)
  exact affineCharacterCompactRank_euler ι ψ (B) (x) (j) _ a card odd.symm nt odd hd f D large deg

theorem sectionEuler_complement (d : ℕ) (r s : ℕ → ℕ)
    (low : ∀ i < d, s i = 0) (dual : ∀ i ≤ d, r i = s (2*d-i)) :
    sectionEuler r d = sectionEuler s (2*d) := by
  unfold sectionEuler
  conv_rhs => rw [show 2*d+1=d+(d+1) by omega,Finset.sum_range_add]
  have z : (∑ i ∈ Finset.range d,(-1:ℤ)^i*(s i:ℤ))=0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [low i (Finset.mem_range.mp hi)]; simp
  rw [z,zero_add,← Finset.sum_range_reflect (fun i ↦ (-1:ℤ)^(d+i)*(s (d+i):ℤ)) (d+1)]
  apply Finset.sum_congr rfl
  intro i hi
  have le : i ≤ d := by simpa using Finset.mem_range.mp hi
  rw [dual i le,show d+(d+1-1-i)=2*d-i by omega]
  have parity : Even (2*d-i) ↔ Even i := by simp only [Nat.even_iff]; omega
  simp only [neg_one_pow_eq_ite,parity]

variable (L : Type) [Field L] [Algebra k L] [Algebra L (Alg k)]

/-- The ordinary rank inequalities are the numerical consequences of
weak Lefschetz. Each row is compared explicitly
with compact cohomology on its descended polynomial graph. -/
structure ArithmeticSectionRestrictions (N D : ℕ) (compact : ℤ → ℕ) where
  rank : ℕ → ℕ → ℕ
  top : ∀ i ≤ N, compact (2*(N:ℤ)-i) = rank N i
  restriction : ∀ d, 0 < d → d < N → ∀ i ≤ d, rank (d+1) i ≤ rank d i
  sectionRanks (d : ℕ) : 0 < d → d ≤ N →
    ∃ (M : IntermediateField L (Alg k)) (_ : FiniteDimensional L M) (_ : Fintype M)
      (P : AffineFlagPhase M d (N-d)), P.phase.totalDegree ≤ D ∧ P.marked = none ∧
        letI := ((algebraMap L M).comp (algebraMap k L)).toAlgebra
        ∀ i ≤ d, rank d i = sectionPhaseRank ι ψ P.restricted (2*d-i)

theorem ArithmeticSectionRestrictions.bound {N D : ℕ} {compact : ℤ → ℕ}
    (F : ArithmeticSectionRestrictions ι ψ L N D compact) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (large : D*2 < ringChar k) (pos : 0 < N)
    (amplitude : ∀ q : ℤ, q < N ∨ 2*(N:ℤ) < q → compact q = 0) (ds : Finset ℤ) :
    ∑ q ∈ ds,compact q ≤ 3*(2*(D*2+1))^N := by
  have curve : F.rank 1 0 ≤ 1 := by
    obtain ⟨M,fd,ft,P,_,_,dual⟩ := F.sectionRanks 1 (by decide) pos
    let := ((algebraMap L M).comp (algebraMap k L)).toAlgebra
    rw [dual 0 (by decide)]
    exact affineCharacterCompactRank_curveTop ι ψ (B) _ _ ((Algebra.ringChar_eq k M) ▸ odd) P.restricted
  apply sectionCompactSum_of_eulerBounds N _ F.rank compact (by omega) pos amplitude F.top curve F.restriction _ ds
  intro d hd le
  obtain ⟨M,fd,ft,P,deg,_,dual⟩ := F.sectionRanks d hd le
  let := ((algebraMap L M).comp (algebraMap k L)).toAlgebra
  have char := Algebra.ringChar_eq k M
  have vanish (i : ℕ) (hi : i < d) : sectionPhaseRank ι ψ P.restricted i = 0 :=
    affineCharacterCompactRank_below ι ψ (B) _ _ odd P.restricted i hi
  rw [sectionEuler_complement d (F.rank d) _ vanish dual]
  exact sectionPhaseRank_euler ι ψ nt (char ▸ odd) hd _ D (char ▸ large) (P.restricted_degree.trans deg)

end DimensionGrowth.BettiPhaseGraph
