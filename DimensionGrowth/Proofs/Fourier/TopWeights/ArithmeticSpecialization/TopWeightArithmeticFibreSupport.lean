/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticSeedPowers
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightFibreMoment
public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightResidueSpectrumRigidity
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightFiniteParameterSupport

/-! The zero-dimensional parameter case of `Claim.detectTopWeight` on precisely the arithmetic
realization used to construct the joint witness, with arbitrary weight ranks. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth
open Deligne EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (raw : EtaleData) (ι : Coeff →+* ℂ)
local notation "σ" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
local notation "H" => (((σ).withBettiGraphRanks ι).withGeometricRanks ι)
variable {k : Type} [Field k] [Fintype k] {p n b : ℕ} (A : Phase k p n) (ψ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (desc : A.definedOver) (size : A.bounded b) (nt : ψ ≠ 1)

include odd desc size nt in
/-- Any nonzero multiplicity in the selected top-weight rank forces the
pointwise fourth-moment exponent, regardless of the size of that rank. -/
theorem arithmeticSeed_pointFourthExponent {V : Set (Vec (Alg k) p)} {z : Vec (Alg k) p}
    (on : z ∈ V) {i : ℕ} (hit : (H).weightRank A ψ z i i ≠ 0) (cut : ∀ j > i, (H).rank A ψ z j = 0)
    {a : ℤ} (moment : ∃ C : ℝ, ∀ E : TopWeightExtension k,
      ∑ x : Vec E.carrier p, V.indicator (fun _ ↦ ‖extensionSum A E.embedding ψ x‖^4)
        (extendVec E.embedding.toRingHom x) ≤ C*residueSize E.carrier^a) : 2*(i:ℤ) ≤ a := by
  obtain ⟨M,mult⟩ := Deligne.arithmeticSeed_residueSpectrum raw ι A ψ odd desc size nt z
  have pos : 0 < ((M.roots i).filter (fun α ↦ ‖α‖ = residueSize (parameterResidueField z)^(((i:ℤ):ℝ)/2))).card :=
    Nat.pos_of_ne_zero (fun h ↦ hit ((mult i i).trans h))
  obtain ⟨α,hα⟩ := Multiset.card_pos_iff_exists_mem.mp pos
  obtain ⟨mem,wt⟩ := Multiset.mem_filter.mp hα
  have hi : i ≤ 2*n := by
    by_contra! high
    have zero := geometricGraphRanks_above_dimension raw ι A size z odd ψ
      ((affineDim_mono (Set.subset_univ (A.domain z))).trans_eq (affineDim_univ n)) high
    rw [Multiset.card_eq_zero.mp ((M.card i).trans zero)] at mem
    exact Multiset.notMem_zero _ mem
  exact compactFibreSpectrum_fourthMoment_exponent M hi cut mem (by simpa using wt) on moment

include odd desc size nt in
/-- With a cutoff in higher degrees, any actual residue spectrum computing
the same original point traces recovers the selected arithmetic rank at
weight i, even if lower weights cancel across several degrees. -/
theorem arithmeticSeed_topRank_of_residueSpectrum {z : Vec (Alg k) p} {alt : EtaleData} {j : Coeff →+* ℂ}
    (M : CompactFibreSpectrum alt j A ψ z) {i : ℕ} (hi : i ≤ 2*n)
    (cut : ∀ d > i, (H).rank A ψ z d = 0) (cutM : ∀ d > i, M.roots d = 0) :
    (H).weightRank A ψ z i i = ((M.roots i).filter (fun α ↦ ‖α‖ = residueSize (parameterResidueField z)^((i:ℝ)/2))).card := by
  obtain ⟨L,mult⟩ := Deligne.arithmeticSeed_residueSpectrum raw ι A ψ odd desc size nt z
  have same := compactFibreSpectrum_topRoots_unique L M hi
    (fun d hd ↦ Multiset.card_eq_zero.mp ((L.card d).trans (cut d hd))) cutM
  change (σ).weightRank A ψ z i i = _
  exact (mult i i).trans (by simpa using congrArg Multiset.card same)

omit A ψ odd desc size nt in
/-- Both conclusions of `Claim.detectTopWeight` on every zero-dimensional parameter test set.
The same complexity constant works for the empty support forced by a < 2i
on arbitrary parameter sets. -/
theorem arithmeticSeed_detectTopWeight_lowDimension (b : ℕ) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n) (ψ : AddChar k ℂ)
      (i : ℕ) (a : ℤ), ringChar k ≠ 2 → ψ ≠ 1 → A.bounded b → A.definedOver →
      ∀ V : Set (Vec (Alg k) p), complexity V b → (dimAtMost V 0 ∨ a < 2*(i:ℤ)) →
      (∀ z ∈ V, ∀ j > i, (H).rank A ψ z j = 0) →
      (∃ C : ℝ, ∀ E : TopWeightExtension k,
        ∑ x : Vec E.carrier p, V.indicator (fun _ ↦ ‖extensionSum A E.embedding ψ x‖^4)
          (extendVec E.embedding.toRingHom x) ≤ C * residueSize E.carrier^a) →
      let S := {z | z ∈ V ∧ (H).weightRank A ψ z i i ≠ 0}
      dimAtMost S (a-2*i) ∧ complexity S D := by
  obtain ⟨d,bounds⟩ := finiteParameterSubset_complexity b
  refine ⟨max b d,?_⟩
  intro k _ _ p n A ψ i a odd nt size desc V cv caseV cut moment S
  by_cases has : S.Nonempty
  · obtain ⟨z,on,hit⟩ := has
    have lower := arithmeticSeed_pointFourthExponent raw ι A ψ odd desc size nt on hit (cut z on) moment
    have small := caseV.resolve_right (not_lt.mpr lower)
    have sub : S ⊆ V := fun _ h ↦ h.1
    refine ⟨?_,(bounds _ _ V S cv small sub).enlarge (le_max_right ..)⟩
    rcases dimAtMost_subset (d:=0) sub small with empty | ⟨e,dim,le⟩
    · exact Or.inl empty
    · exact Or.inr ⟨e,dim,le.trans (by simpa using sub_nonneg.mpr lower)⟩
  · have empty := Set.not_nonempty_iff_eq_empty.mp has
    refine ⟨Or.inl empty,?_⟩
    rw [empty]
    exact ⟨cv.1.trans (le_max_left ..),[],by simp,by simp,by simp⟩

end DimensionGrowth
