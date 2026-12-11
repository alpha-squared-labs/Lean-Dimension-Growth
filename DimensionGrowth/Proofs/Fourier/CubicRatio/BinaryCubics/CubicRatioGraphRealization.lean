/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSmoothPublicRanks
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioHorizontalFourthMoment
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalPhaseCompactModule

/-! Cubic ratio bounds on the simultaneous arithmetic realization. Compact ranks agree on bounded
fibres, and top-weight multiplicities are tested using the trace and moment statements on this
very realization. -/
public noncomputable section
namespace DimensionGrowth.CubicRatio
open RatioLeray
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
variable (seed : EtaleData)
local notation "E₀" => ((seed.withBettiGraphRanks geometricCoefficientEmbedding).withGeometricRanks geometricCoefficientEmbedding)
private theorem graphRank_eq {k : Type} [Field k] [Fintype k] {p n b : ℕ} (A : Phase k p n)
    (size : A.bounded b) (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) (w : Vec (Alg k) p) (d : ℕ) :
    (E₀).rank A ψ w d = referenceEtale.rank A ψ w d :=
  (Fourier.originalPhaseCompactModule_finrank A size odd geometricCoefficientEmbedding ψ w d seed).symm.trans
    (Fourier.originalPhaseCompactModule_finrank A size odd geometricCoefficientEmbedding ψ w d referenceEtaleGraphSeed)

private theorem graphFourierSupport (fourier : Claim.fourierSupport (E₀)) : Claim.fourierSupport referenceEtale := by
  intro b
  obtain ⟨c,p,test⟩ := fourier b
  refine ⟨c,max 2 p,?_⟩
  intro k _ _ large a n m T ψ nt size u finite d i
  have odd : ringChar k ≠ 2 := by omega
  have h := test k (by omega) a n m T ψ nt size u finite d i
  simpa only [graphRank_eq seed T.family size.2.2.2.1 odd] using h

private theorem topWeight_last_onGraph (trace : Claim.traceAndWeights (E₀)) {k : Type} [Field k] [Fintype k]
    {m : ℕ} (P : Poly k m) (hom : P.IsHomogeneous 3) (U : k) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    (odd : ringChar k ≠ 2) (w : Vec (Alg k) (m+1))
    (cut : w (Fin.last m) ≠ 0 → (E₀).rank (ratioPhase P U) ψ w (2*m) = 0)
    (top : (E₀).weightRank (ratioPhase P U) ψ w (2*m) (2*m) ≠ 0) : w (Fin.last m) = 0 := by
  by_contra last
  let k₀ := Deligne.parameterResidueField w
  let x := Deligne.residueParameter w
  have facts := trace k (m+1) (m+1) (ratioPhase P U) ψ odd (phase_definedOver P U)
    ⟨_,phase_bounded P hom.totalDegree_le U⟩ nt k₀ (Deligne.parameterResidueField w).val x
  obtain ⟨card,_,weights,_⟩ := facts.1 (2*m)
  have empty := Multiset.card_eq_zero.mp (card.trans (cut last))
  have wt := weights (2*m)
  rw [empty] at wt
  exact top (by simpa only [show extendVec (Deligne.parameterResidueField w).val.toRingHom x = w from rfl,
    Multiset.filter_zero,Multiset.card_zero] using wt)

/-- No identification of the weight fields of two different signatures
is needed. Each weighted support is estimated in its own trace model. -/
theorem cubicRatio_graphRealization (fourier : Claim.fourierSupport (E₀)) (detect : Claim.detectTopWeight (E₀))
    (trace : Claim.traceAndWeights (E₀)) (betti : Claim.uniformBetti (E₀))
    (ratio : Claim.ratioDescent (E₀)) : Claim.cubicRatio (E₀) := by
  obtain ⟨pRatio,descent⟩ := ratio
  obtain ⟨p₂,b₂,t₂⟩ := topWeightSupport_of_horizontalCutoffOn (E₀) trace betti detect 2 (by decide)
  obtain ⟨p₃,b₃,t₃⟩ := topWeightSupport_of_horizontalCutoffOn (E₀) trace betti detect 3 (by decide)
  obtain ⟨p₄,b₄,hd⟩ := ternaryHighSupport_bound (graphFourierSupport seed fourier)
  refine ⟨p₂+p₃+p₄+pRatio+4,max b₂ (max b₃ b₄),8,by norm_num,?_⟩
  intro k _ _ large m hm P U ψ unit nt hom sq eff A W D
  have prime : 3 < ringChar k := by omega
  have odd : ringChar k ≠ 2 := by omega
  have tame : Nat.Coprime 3 (ringChar k) :=
    (Nat.coprime_primes (by decide : Nat.Prime 3) (CharP.char_is_prime k (ringChar k))).mpr (by omega)
  have nz : P ≠ 0 := fun eq ↦ sq.ne_zero (by simp [geometric,eq])
  have same := graphRank_eq seed A (phase_bounded P hom.totalDegree_le U) odd ψ
  have cut (w : Vec (Alg k) (m+1)) (d : ℕ) (row : 2*m < d ∨ 2*m ≤ d ∧ w (Fin.last m) ≠ 0) :
      (E₀).rank A ψ w d = 0 := by
    rcases hm with rfl | rfl
    · by_cases gt : 4 < d
      · exact (same w d).trans (binaryCubicRatio_rank_zero_above P hom sq U unit ψ nt odd tame w d gt)
      rcases row with impossible | ⟨ge,hκ⟩
      · omega
      obtain rfl : d = 4 := by omega
      exact (descent k (by omega) ψ nt).1 P U w hom sq eff unit hκ
    · rw [same]
      by_cases sm : singularCone (geometric P) ⊆ {0}
      · exact smoothTernary_rankCutoff P hom U unit ψ nt sm prime w d (by omega)
      · exact singularTernary_rankCutoff prime P hom eff sm U unit ψ nt w d row
  have bound := fun w d (gt : 2*m < d) ↦ cut w d (Or.inl gt)
  have last (w : Vec (Alg k) (m+1)) := topWeight_last_onGraph seed trace P hom U ψ nt odd w
    (fun hκ ↦ cut w (2*m) (Or.inr ⟨le_rfl,hκ⟩))
  have point := cubicRatio_pointwise hm (by omega) P hom sq eff U unit ψ nt
  rcases hm with rfl | rfl
  · obtain ⟨cx,dim⟩ := t₂ k P U ψ (by omega) unit nt (hom.totalDegree nz) bound last
    exact ⟨bound,cx.enlarge (le_max_left ..),dim,last,fun h ↦ (by omega : False).elim,point⟩
  · obtain ⟨cx,dim⟩ := t₃ k P U ψ (by omega) unit nt (hom.totalDegree nz) bound last
    obtain ⟨dc,cd⟩ := hd k (by omega) P U ψ hom.totalDegree_le nz unit nt
    have eq : D = {w | ∃ i ≥ 5, referenceEtale.rank (ratioPhase P U) ψ w i ≠ 0} := by
      dsimp only [D]
      simp only [same]
      rfl
    exact ⟨bound,cx.enlarge (by omega),dim,last,fun _ ↦ eq ▸ ⟨dc.enlarge (by omega),cd⟩,point⟩

end DimensionGrowth.CubicRatio
