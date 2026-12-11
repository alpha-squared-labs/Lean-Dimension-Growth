/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioHorizontalFourthMoment
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.RatioBinaryCubicPublicRanks
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioHighSupport
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioAllPointwise

/-! The binary part of `Claim.cubicRatio` and the reduction of the full statement to
the two geometric ternary assertions, with all uniform constants. -/
public noncomputable section
namespace DimensionGrowth.CubicRatio
open RatioLeray
set_option autoImplicit false

/-- With the `Claim.detectTopWeight` detection theorem, every statement of the binary case
of `Claim.cubicRatio` holds uniformly for every reduced homogeneous binary cubic. -/
theorem binaryCubicRatio_of_detection (detect : Claim.detectTopWeight referenceEtale) :
    ∃ p₀ b : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (P : Poly k 2) (U : k) (ψ : AddChar k ℂ), U ≠ 0 → ψ ≠ 1 →
      P.IsHomogeneous 3 → Squarefree (geometric P) →
      let A := ratioPhase P U
      let S := {z | referenceEtale.weightRank A ψ z 4 4 ≠ 0}
      (∀ z, ∀ i > 4, referenceEtale.rank A ψ z i = 0) ∧ complexity S b ∧ dimAtMost S 1 ∧
      (∀ z ∈ S, z 2 = 0) ∧
      ∀ z : Vec k 3, ‖extensionSum A (Algebra.ofId k (Alg k)) ψ z‖ ≤ 8 * residueSize k^2 := by
  obtain ⟨p,b,test⟩ := topWeightSupport_of_horizontalCutoff detect 2 (by decide)
  refine ⟨max 3 p,b,?_⟩
  intro k _ _ large P U ψ unit nt hom sq A S
  have odd : ringChar k ≠ 2 := by omega
  have tame : Nat.Coprime 3 (ringChar k) := ((CharP.char_is_prime k (ringChar k)).coprime_iff_not_dvd.mpr
    (fun dv ↦ (show 3 < ringChar k by omega).not_ge (Nat.le_of_dvd (by decide) dv))).symm
  have nz : P ≠ 0 := fun eq ↦ sq.ne_zero (by simp [geometric,eq])
  have cut := binaryCubicRatio_rank_zero_above P hom sq U unit ψ nt odd tame
  have sup := binaryCubicRatio_topWeight_last P hom sq U unit ψ nt odd tame
  obtain ⟨cx,dim⟩ := test k P U ψ (by omega) unit nt (hom.totalDegree nz) cut sup
  exact ⟨cut,cx,dim,sup,cubicRatio_binaryPointwise P hom sq tame U unit ψ nt⟩

/-- Once the ternary rank cutoff and the κ=0 containment are known, the
Fourier and weight-detection parents give the full public `Claim.cubicRatio` statement. -/
theorem cubicRatio_of_ternaryCutoff (fourier : Claim.fourierSupport referenceEtale)
    (detect : Claim.detectTopWeight referenceEtale) (pₜ : ℕ)
    (ternary : ∀ (k : Type) [Field k] [Fintype k], pₜ < ringChar k →
      ∀ (P : Poly k 3) (U : k) (ψ : AddChar k ℂ), U ≠ 0 → ψ ≠ 1 → P.IsHomogeneous 3 →
      Squarefree (geometric P) → effective P = 3 →
      let A := ratioPhase P U
      (∀ z, ∀ i > 6, referenceEtale.rank A ψ z i = 0) ∧
      (∀ z, referenceEtale.weightRank A ψ z 6 6 ≠ 0 → z (Fin.last 3) = 0)) :
    Claim.cubicRatio referenceEtale := by
  obtain ⟨p₂,b₂,bin⟩ := binaryCubicRatio_of_detection detect
  obtain ⟨p₃,b₃,det⟩ := topWeightSupport_of_horizontalCutoff detect 3 (by decide)
  obtain ⟨p₄,b₄,hs⟩ := ternaryHighSupport_bound fourier
  let b := max b₂ (max b₃ b₄)
  refine ⟨p₂+p₃+p₄+pₜ+4,b,8,by norm_num,?_⟩
  intro k _ _ large m hm P U ψ unit nt hom sq eff A S D
  rcases hm with rfl|rfl
  · obtain ⟨cut,cx,dim,sup,point⟩ := bin k (by omega) P U ψ unit nt hom sq
    exact ⟨cut,cx.enlarge (le_max_left ..),dim,sup,fun h ↦ (by omega : False).elim,point⟩
  · obtain ⟨cut,sup⟩ := ternary k (by omega) P U ψ unit nt hom sq eff
    have nz : P ≠ 0 := fun eq ↦ sq.ne_zero (by simp [geometric,eq])
    obtain ⟨cx,dim⟩ := det k P U ψ (by omega) unit nt (hom.totalDegree nz) cut sup
    obtain ⟨cd,pos⟩ := hs k (by omega) P U ψ hom.totalDegree_le nz unit nt
    refine ⟨cut,cx.enlarge (by dsimp [b];omega),dim,sup,fun _ ↦ ⟨cd.enlarge (by dsimp [b];omega),pos⟩,?_⟩
    exact cubicRatio_pointwise (Or.inr rfl) (by omega) P hom sq eff U unit ψ nt

end DimensionGrowth.CubicRatio
