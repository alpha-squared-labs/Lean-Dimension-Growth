/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelOpenPair
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometricAmplitude
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricConstructiblePhaseRank

/-! At a nonzero-output pair the actual compact dimension bounds the
last contributing Fourier degree. This gives the row amplitude directly
on the original, normalized finite-field sum. -/
public noncomputable section
namespace DimensionGrowth
open EllipticArtinSchreier

theorem nonzeroOutput_pairBound_at_stalk (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : EndpointOrthogonality.OpenEndpointOrthogonality (base.withGeometricRanks ι)) (b : ℕ) :
    ∃ (p : ℕ) (C : ℝ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p<ringChar k →
      ∀ (n f t : ℕ) (E : Endpoint k n f t) (H : NormalForms k t f) (M : NormalForms (Alg k) t f),
      E.H=M.outputs → (∀ i,M.outputs i=geometric (H.outputs i)) → E.G=geometric H.residual →
      E.normalOpen={x | M.mapValue x≠0} → complexity E.openSet b → algebraicSet E.openSetᶜ →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ (h l : Vec k n) (e : ℕ),
      let T := nonzeroOutputPairTwists H M
      let y := normalPair_twistFrame E.frame (Fin.append (extendVec (algebraMap k (Alg k)) h)
        (extendVec (algebraMap k (Alg k)) l))
      dimAtMost (T.domain (front (n:=f+t) y)) e →
      ∃ i≤2*e, (i=0 ∨ (base.withGeometricRanks ι).rank T.family ψ y i≠0) ∧
        ‖E.original ψ h l true‖≤C*residueSize k^((f:ℝ)-2+(i:ℝ)/2) := by
  classical
  let A := base.withGeometricRanks ι
  obtain ⟨p,C,pos,bound⟩ := nonzeroOutput_pairBound_of_open A orth (geometricRanks_fibre base ι) b
  refine ⟨max p 2,C,pos,?_⟩
  intro k _ _ high n f t E H M forms outputDefs residual mask size op ψ nt h l e T y dim
  have odd : ringChar k≠2 := by omega
  have same := nonzeroOutput_reducedPair_eq_fibre E H M forms outputDefs residual mask h l
  change E.reduced h l true=T.family.geometricFibre y at same
  have domain : (E.reduced h l true).domain 0=T.domain (front y) :=
    congrArg (fun phase : Phase k 0 (t+2) ↦ phase.domain 0) same
  have above (i : ℕ) (late : 2 * e < i) : A.rank T.family ψ y i=0 := by
    rw [geometricRanks_fibre base ι k _ _ T.family ψ y i,←same]
    exact E.geometricRanks_reduced_above_dimension h l true ⟨b,size⟩ base odd ι ψ (domain ▸ dim) late
  let active (i : ℕ) := A.rank T.family ψ y i≠0
  let i := Nat.findGreatest active (2*e)
  refine ⟨i,Nat.findGreatest_le _,or_iff_not_imp_left.mpr (Nat.findGreatest_of_ne_zero rfl),?_⟩
  apply bound k ((le_max_left ..).trans_lt high) n f t E H M forms outputDefs residual mask size op ψ nt h l i
  intro s gt
  by_cases small : s≤2*e
  · exact not_not.mp (Nat.findGreatest_is_greatest (P:=active) gt small)
  · exact above s (lt_of_not_ge small)

end DimensionGrowth
