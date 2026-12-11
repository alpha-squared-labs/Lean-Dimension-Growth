/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiPureTorusBounds
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteCoordinateCharacters

/-! Apply the pure toric estimate after the quadratic coordinate cover to
the compact ranks on the original geometric flags. The characteristic
threshold and the rank bound depend only on the presentation sizes. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

theorem SectionTraceFlag.bound_of_pureTori {k : Type} [Field k] [Fintype k] {ψ : AddChar k ℂ}
    {L : Type} [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)] {K : Type} [Field K]
    {ι : K →+* ℂ} {N D : ℕ} {signed : Bool} {compact : ℤ → ℕ}
    (A : SectionTraceFlag ψ L ι N D signed compact)
    (residual : ∀ t,2≤t → NonseparatedPureTorusDegrees t) (pos : 0<N)
    (large : D*2 < ringChar k) (odd : ringChar k≠2) (nt : ψ≠1) (ds : Finset ℤ) :
    ∑ q ∈ ds,compact q ≤ 3*(2*(D*2+1))^N := by
  apply A.bound_of_eulerBounds _ (by omega) pos _ ds
  intro d dp le
  obtain ⟨M,fd,ft,f,u,deg,_,trace⟩ := A.sectionTrace d dp le
  have char : ringChar M=ringChar k := (Algebra.ringChar_eq L M).symm.trans (Algebra.ringChar_eq k L).symm
  have ntM := descendedTraceCharacter_nontrivial (L:=M) _ (descendedTraceCharacter_nontrivial (L:=L) ψ nt)
  exact (A.row d).euler_le_of_trace ι d _ _ (affineEulerDegree_of_pureTori residual _ ntM (char ▸ odd)
    dp f u D (char ▸ large) deg) trace

end DimensionGrowth.BettiPhaseGraph
namespace DimensionGrowth
open BettiPhaseGraph EllipticArtinSchreier

/-- Geometric flags on the actual project compact modules for the
single-coordinate phase charts. -/
def AmbientSectionFlagInput (ι : Coeff →+* ℂ) : Prop :=
  ∀ (m n e : ℕ), 0 < m → ∀ (k : Type) [Field k] [Fintype k] (ψ : AddChar k ℂ),
      (e+1)*2 < ringChar k → ringChar k≠2 → ψ≠1 →
      ∀ (L : IntermediateField k (Alg k)) [FiniteDimensional k L] [Fintype L],
        AdditiveSectionFlags ι ψ L (m:=m) (n:=n) 1 (e+1) ∧
          ∀ j : Fin m,SignedSectionFlags ι ψ L (n:=n) (X j) (e+1)

/-- Only pure, nonseparated arithmetic phases of dimension at least two
and the geometric section flags enter this sufficient condition for BETTI. -/
theorem uniformBetti_of_pureToricSectionFlags (seed : EtaleData) (ι : Coeff →+* ℂ)
    (inputs : (∀ d,2≤d → NonseparatedPureTorusDegrees d) ∧
      AmbientSectionFlagInput ι) :
    Claim.uniformBetti ((seed.withBettiGraphRanks ι).withGeometricRanks ι) := by
  obtain ⟨residual,flags⟩ := inputs
  apply uniformBetti_of_ambientCoordinateBounds
  intro m r e pos
  let B := 2*((e+1)*2+1)
  refine ⟨3*B^(m+r),(e+1)*2,?_⟩
  intro k _ _ ψ large odd nt L _ _ n hn
  have cap : 3*B^(m+n)≤3*B^(m+r) := Nat.mul_le_mul_left 3
    (Nat.pow_le_pow_right (by dsimp [B]; omega) (Nat.add_le_add_left hn m))
  obtain ⟨add,sign⟩ := flags m n e pos k ψ large odd nt L
  constructor
  · intro _ p deg
    obtain ⟨jx,⟨flag⟩⟩ := add p deg
    exact ⟨jx,fun ds ↦ (flag.bound_of_pureTori residual (by omega) large odd nt ds).trans cap⟩
  · intro j _ p deg
    obtain ⟨jx,forEt⟩ := sign j p deg
    refine ⟨jx,fun et ds ↦ ?_⟩
    obtain ⟨flag⟩ := forEt et
    exact (flag.bound_of_pureTori residual (by omega) large odd nt ds).trans cap

end DimensionGrowth
