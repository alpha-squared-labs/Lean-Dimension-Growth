/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSecondMoment
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioRankGraph
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTraceBounds
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleTraceRealization
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.BettiUniformBound

/-! On the hyperplane κ=0 the already established second moment and the
degree cutoff give the fourth moment used to bound the top-weight locus. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.CubicRatio
set_option autoImplicit false
set_option quotPrecheck false

private theorem lastHyperplane_complexity {K : Type} [Field K] (m : ℕ) :
    complexity {z : Vec K (m+1) | z (Fin.last m) = 0} (m+1+1+1) := by
  let W : Chart K (m+1) := ⟨[X (Fin.last m)],[]⟩
  have bound : W.bounded 1 := by simp [W,Chart.bounded]
  have eq : {z : Vec K (m+1) | z (Fin.last m) = 0} = W.carrier := by ext; simp [W,Chart.carrier]
  exact eq ▸ Chart.complexity_carrier bound

/-- Restricting to the last-coordinate hyperplane loses no frequency
factor. The fourth moment there is at most 6 C² Q^(4m+1) whenever
the pointwise bound on the hyperplane is C Q^m. -/
theorem horizontalFourthMoment {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E]
    [Algebra k E] [FiniteDimensional k E] (j : E →ₐ[k] Alg k) {m : ℕ} (hm : 0 < m)
    (P : Poly k m) (deg : P.totalDegree = 3) (U : k) (unit : U ≠ 0) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    (C : ℝ) (bound : ∀ l : Vec E m, ‖extensionSum (ratioPhase P U) j ψ (Fin.snoc l 0)‖ ≤ C * residueSize E^m) :
    ∑ x : Vec E (m+1), ({z : Vec (Alg k) (m+1) | z (Fin.last m) = 0} : Set _).indicator
      (fun _ ↦ ‖extensionSum (ratioPhase P U) j ψ x‖^4) (extendVec j.toRingHom x) ≤
      6*C^2*residueSize E^(4*m+1) := by
  classical
  let A := ratioPhase P U
  let Q := residueSize E
  rw [← (Fin.snocEquiv (fun _ : Fin (m+1) ↦ E)).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  have indicator (l : Vec E m) (s : E) :
      ({z : Vec (Alg k) (m+1) | z (Fin.last m) = 0} : Set _).indicator
        (fun _ ↦ ‖extensionSum A j ψ (Fin.snoc l s)‖^4) (extendVec j.toRingHom (Fin.snoc l s)) =
      if s=0 then ‖extensionSum A j ψ (Fin.snoc l 0)‖^4 else 0 := by
    simp only [Set.indicator_apply,Set.mem_ofPred_eq,extendVec,Fin.snoc_last,map_eq_zero]
    split <;> simp_all
  change (∑ l : Vec E m, ∑ s : E, ({z : Vec (Alg k) (m+1) | z (Fin.last m) = 0} : Set _).indicator
    (fun _ ↦ ‖extensionSum A j ψ (Fin.snoc l s)‖^4) (extendVec j.toRingHom (Fin.snoc l s))) ≤ _
  simp_rw [indicator]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  let t (l : Vec E m) := ‖extensionSum A j ψ (Fin.snoc l 0)‖
  have est := cubicRatio_extensionSecondMoment hm P deg U unit ψ nt j 0
  calc
    ∑ l : Vec E m, (t l)^4 ≤ ∑ l : Vec E m, (C*Q^m)^2*(t l)^2 := by
      apply Finset.sum_le_sum
      intro l _
      rw [show (t l)^4 = (t l)^2*(t l)^2 by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (bound l) 2) (sq_nonneg _)
    _ = (C*Q^m)^2 * ∑ l : Vec E m, (t l)^2 := (Finset.mul_sum ..).symm
    _ ≤ (C*Q^m)^2 * (6*Q^(2*m+1)) := mul_le_mul_of_nonneg_left est (sq_nonneg _)
    _ = _ := by
      change _ = 6*C^2*Q^(4*m+1)
      rw [show 4*m+1 = m*2+(2*m+1) by omega,pow_add,pow_mul]
      ring

/-- For the ratio phase, `Claim.detectTopWeight` gives uniform complexity and affine dimension at
most one for the top-weight support once the upper-rank cutoff and containment in the
last-frequency hyperplane are known. -/
theorem topWeightSupport_of_horizontalCutoffOn (H : EtaleData) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H) (detect : Claim.detectTopWeight H) (m : ℕ) (hm : 0 < m) :
    ∃ p₀ b : ℕ, ∀ (k : Type) [Field k] [Fintype k] (P : Poly k m) (U : k) (ψ : AddChar k ℂ),
      p₀ < ringChar k → U ≠ 0 → ψ ≠ 1 → P.totalDegree = 3 →
      let A := ratioPhase P U
      let S := {w | H.weightRank A ψ w (2*m) (2*m) ≠ 0}
      (∀ w, ∀ i > 2*m, H.rank A ψ w i = 0) →
      (∀ w ∈ S, w (Fin.last m) = 0) → complexity S b ∧ dimAtMost S 1 := by
  let size := ((m+1)+(m+1)+1)+4+1
  obtain ⟨C,p₀,est⟩ := extensionSum_of_geometricRank H trace betti size
  obtain ⟨b,det⟩ := detect size
  refine ⟨max 2 p₀,b,?_⟩
  intro k _ _ P U ψ good unit nt deg A S cut support
  let V := {z : Vec (Alg k) (m+1) | z (Fin.last m) = 0}
  have odd : ringChar k ≠ 2 := by omega
  have cx : complexity V size := (lastHyperplane_complexity m).enlarge (by dsimp [size];omega)
  have bound := phase_bounded P deg.le U
  have applyDetect := det k (m+1) (m+1) A ψ (2*m) (↑(4*m+1):ℤ) odd nt bound (phase_definedOver P U) V cx
    (fun w _ ↦ cut w)
  have moment : ∃ D : ℝ, ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
      (j : E →ₐ[k] Alg k), ∑ x : Vec E (m+1), V.indicator (fun _ ↦ ‖extensionSum A j ψ x‖^4)
        (extendVec j.toRingHom x) ≤ D*residueSize E^(↑(4*m+1):ℤ) := by
    refine ⟨6*(C:ℝ)^2,?_⟩
    intro E _ _ _ _ j
    rw [zpow_natCast]
    apply horizontalFourthMoment j hm P deg U unit ψ nt
    intro l
    have e := (est k (m+1) (m+1) A ψ (by omega) odd (phase_definedOver P U) bound nt E j (Fin.snoc l 0)).1
      (2*m) (cut _)
    simpa [Nat.cast_mul,Real.rpow_natCast] using e
  obtain ⟨dim,complex⟩ := applyDetect moment
  have eq : {w | w ∈ V ∧ H.weightRank A ψ w (2*m) ↑(2*m) ≠ 0} = S :=
    Set.ext fun w ↦ ⟨fun h ↦ h.2,fun h ↦ ⟨support w h,h⟩⟩
  have num : (↑(4*m+1):ℤ)-2*↑(2*m) = 1 := by push_cast;ring
  exact ⟨eq ▸ complex,by simpa only [eq,num] using dim⟩

/-- Fourth-moment detection on the selected reference realization. -/
theorem topWeightSupport_of_horizontalCutoff (detect : Claim.detectTopWeight referenceEtale) (m : ℕ) (hm : 0 < m) :
    ∃ p₀ b : ℕ, ∀ (k : Type) [Field k] [Fintype k] (P : Poly k m) (U : k) (ψ : AddChar k ℂ),
      p₀ < ringChar k → U ≠ 0 → ψ ≠ 1 → P.totalDegree = 3 →
      let A := ratioPhase P U
      let S := {w | referenceEtale.weightRank A ψ w (2*m) (2*m) ≠ 0}
      (∀ w, ∀ i > 2*m, referenceEtale.rank A ψ w i = 0) →
      (∀ w ∈ S, w (Fin.last m) = 0) → complexity S b ∧ dimAtMost S 1 :=
  topWeightSupport_of_horizontalCutoffOn referenceEtale Deligne.referenceEtale_traceAndWeights
    referenceEtale_uniformBetti detect m hm

end DimensionGrowth.CubicRatio
