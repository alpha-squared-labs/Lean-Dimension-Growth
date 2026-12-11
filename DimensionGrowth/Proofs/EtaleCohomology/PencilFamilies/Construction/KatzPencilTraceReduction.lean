/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzAffinePencilTrace
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzWittMemberTrace
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzPencilCohomologicalDimension
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzGeometricPencilPunctures

/-! Residual top compact vanishing is available as an input to the
character-weighted estimate on the original proper members. -/

public noncomputable section
namespace DimensionGrowth.Katz
open CategoryTheory.Limits
open scoped TensorProduct

/-- The remaining trace estimate can use rational tameness and the top
compact vanishing of the finite-field and integral character sheaves. -/
abbrev ProperPencilResidualTraceBound (ι : ℚ_[2] →+* ℂ) (n b : ℕ) (C : ℝ) (p₀ : ℕ) : Prop :=
  ProperPencilTraceBoundOn ι n b C p₀ (fun k _ _ P ↦
    P.hasTrivialWildAction (ringChar k) ∧ P.residualTopVanishes ∧ P.finiteTopVanishes)

theorem properPencilTraceBound_of_residual (ι : ℚ_[2] →+* ℂ) (n b : ℕ) (C : ℝ) (p₀ : ℕ)
    (h : ProperPencilResidualTraceBound ι n b C p₀) :
    ∃ cutoff, ProperPencilTraceBound ι n b C cutoff := by
  obtain ⟨N,top⟩ := ProjectivePencil.quadricCubic_twistedLineCompactTwo_uniform n
  refine ⟨max p₀ N,?_⟩
  intro k _ _ large Q F v hq hf ψ nt nv T geom wild
  have vanish := top k ((le_max_right ..).trans_lt large) Q F v hq hf
  exact h k ((le_max_left ..).trans_lt large) Q F v hq hf ψ nt nv geom ⟨wild,vanish,vanish.finite⟩

/-- Properties already available for the original proper direct images and for
the finite, ordinary inverse-limit and continuous realizations of this character. -/
structure PencilTwistControl {k : Type} [Field k] [Fintype k] {n : ℕ}
    (P : ProjectivePencil k n 2) {ι : ℚ_[2] →+* ℂ} {ψ : AddChar k ℂ}
    (c : ComplexWittCharacter ι ψ) : Prop where
  wild : P.hasTrivialWildAction (ringChar k)
  finiteTop : P.finiteTopVanishes
  punctures : P.hasBoundedTwistPunctures (ProjectivePencil.pencilExceptionalDegree n)
  rationalTop : ∀ (i : ℕ) (K : Type) [Field K] [Algebra k K] [IsAlgClosed K],
    Subsingleton (ℚ_[2] ⊗[ℤ_[2]] ↑(limit (P.wittTwistedCompactTower i c.character K 2)))
  continuousAboveOne : ∀ (i : ℕ) (K : Type) [Field K] [Algebra k K] [IsAlgClosed K],
    ∀ d : ℕ, 1 < d → IsZero (P.wittContinuousCompactGroup i c.character K (d : ℤ))

theorem pencilTwistControl_of_top {k : Type} [Field k] [Fintype k] {n : ℕ}
    (Q F : Poly k (n+1)) (v : Vec k n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3)
    {ι : ℚ_[2] →+* ℂ} {ψ : AddChar k ℂ} (c : ComplexWittCharacter ι ψ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (wild : (ProjectivePencil.quadricCubic Q F v hq hf).hasTrivialWildAction (ringChar k))
    (top : (ProjectivePencil.quadricCubic Q F v hq hf).finiteTopVanishes) :
    PencilTwistControl (ProjectivePencil.quadricCubic Q F v hq hf) c := by
  let P := ProjectivePencil.quadricCubic Q F v hq hf
  have oddK (K : Type) [Field K] [Algebra k K] : NeZero (2 : K) := ⟨by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr (Ring.two_ne_zero (R := k) odd)⟩
  exact ⟨wild,top,ProjectivePencil.quadricCubic_boundedPunctures n k Q F v hq hf,
    fun i K _ _ _ ↦ top.wittTwistedRationalTwo P i c.character K (c.character_ne_one ι ψ nt),
    fun i K _ _ _ ↦ top.wittContinuousCompactAboveOne P i c.character K (c.character_ne_one ι ψ nt)⟩

/-- The proper trace estimate inside the characteristic-zero field of the
original character, with the second compact groups of its own tower zero. -/
@[expose] def ProperPencilWittTraceBound (ι : ℚ_[2] →+* ℂ) (n b : ℕ) (C : ℝ) (p₀ : ℕ) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (Q F : Poly k (n+1)) (v : Vec k n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3)
      (ψ : AddChar k ℂ) (c : ComplexWittCharacter ι ψ), ψ ≠ 1 → v ≠ 0 →
    let P := ProjectivePencil.quadricCubic Q F v hq hf
    (∀ z : Alg k, P.memberGeometry z (n-3) b) → PencilTwistControl P c →
    ∀ (p e : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^e), 2 ≠ p →
    ‖c.rationalEmbedding (∑ t : k, c.rationalCharacter t * c.rationalScalars (P.rationalMemberEulerTrace t p e card))‖
      ≤ C * residueSize k^(((n-2+b : ℕ) : ℝ)/2)

theorem properPencilTraceBound_of_witt (ι : ℚ_[2] →+* ℂ) (n b : ℕ) (C : ℝ) (p₀ : ℕ)
    (h : ProperPencilWittTraceBound ι n b C p₀) :
    ∃ cutoff, ProperPencilTraceBound ι n b C cutoff := by
  apply properPencilTraceBound_of_residual ι n b C p₀
  intro k _ _ large Q F v hq hf ψ nt nv P geom good p e _ _ card hp
  have odd : ringChar k ≠ 2 := (ringChar.eq k p) ▸ hp.symm
  let c := complexWittCharacter ι ψ odd
  rw [← c.weightedSum]
  exact h k large Q F v hq hf ψ c nt nv geom
    (pencilTwistControl_of_top Q F v hq hf c nt odd good.1 good.2.2) p e card hp

end DimensionGrowth.Katz
