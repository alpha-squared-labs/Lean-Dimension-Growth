/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticPointStratum
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightFiniteParameterSupport

/-! The End stratification of the common arithmetic realization on a
zero-dimensional parameter locus, with a single budget for all finite fields. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth
open Deligne EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The pieces, their size bounds and the compact End traces required by `Claim.detectTopWeight`
on one parameter set. -/
@[expose] def TopWeightStrataOn {k : Type} [Field k] [Fintype k] {p n : ℕ}
    (H : EtaleData) (A : Phase k p n) (ψ : AddChar k ℂ) (i : ℕ)
    (V : Set (Vec (Alg k) p)) (D : ℕ) : Prop :=
  ∃ m ≤ D, ∃ S : Fin m → Set (Vec (Alg k) p),
    {z | z ∈ V ∧ H.weightRank A ψ z i i ≠ 0} = ⋃ t, S t ∧
    (∀ t, complexity (S t) D) ∧ ∀ t, ∃ (a B : ℕ), affineDim (S t) = a ∧
      (∀ z ∈ S t, ∑ j ∈ Finset.range (2*n+1), H.rank A ψ z j ≤ B) ∧
      Nonempty (TopWeightEndomorphismData H A ψ i a (S t))

variable {k : Type} [Field k] [Fintype k] {p n : ℕ}
    {H : EtaleData} {A : Phase k p n} {ψ : AddChar k ℂ} {i : ℕ} {V : Set (Vec (Alg k) p)}

private theorem enlargeStrata {d D : ℕ} (le : d ≤ D) (h : TopWeightStrataOn H A ψ i V d) :
    TopWeightStrataOn H A ψ i V D := by
  obtain ⟨m,small,S,cover,charts,pieces⟩ := h
  exact ⟨m,small.trans le,S,cover,fun t ↦ (charts t).enlarge le,pieces⟩

private theorem emptyStrata (D : ℕ) (empty : ¬ ∃ z ∈ V, H.weightRank A ψ z i i ≠ 0) :
    TopWeightStrataOn H A ψ i V D := by
  refine ⟨0,Nat.zero_le _,Fin.elim0,?_,fun t ↦ t.elim0,fun t ↦ t.elim0⟩
  ext z
  simp only [Set.mem_ofPred_eq,Set.mem_iUnion,IsEmpty.exists_iff,iff_false]
  exact fun h ↦ empty ⟨z,h⟩

variable (raw : EtaleData) (ι : Coeff →+* ℂ)
local notation "σ" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
local notation "G" => (((σ).withBettiGraphRanks ι).withGeometricRanks ι)

/-- Enumerating the actual support gives point strata of dimension zero.
Both the number of strata and all their chart complexities depend only on b. -/
theorem arithmeticSeed_finiteParameterStrata (b : ℕ) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n)
      (ψ : AddChar k ℂ) (i : ℕ), ringChar k ≠ 2 → ψ ≠ 1 → A.bounded b → A.definedOver →
      ∀ V : Set (Vec (Alg k) p), complexity V b → dimAtMost V 0 → TopWeightStrataOn (G) A ψ i V D := by
  classical
  obtain ⟨D,bound⟩ := finiteParameterSubset_bounds b
  refine ⟨D,?_⟩
  intro k _ _ p n A ψ i odd nt size desc V cv dim
  let T := {z | z ∈ V ∧ (G).weightRank A ψ z i i ≠ 0}
  have sub : T ⊆ V := fun _ h ↦ h.1
  let := ((fourPolar_finite_of_dimZero V dim).subset sub).fintype
  let e := (Fintype.equivFin T).symm
  let S (t : Fin (Fintype.card T)) : Set (Vec (Alg k) p) := {(e t).val}
  refine ⟨Fintype.card T,(Set.fintypeCard_eq_ncard T).trans_le (bound _ _ V T cv dim sub).1,S,?_,?_,?_⟩
  · ext z
    change z ∈ T ↔ _
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨e.symm ⟨z,h⟩,by simp [S]⟩
    · intro h
      obtain ⟨t,ht⟩ := Set.mem_iUnion.mp h
      rw [Set.mem_singleton_iff.mp ht]
      exact (e t).property
  · exact fun t ↦ (bound _ _ V (S t) cv dim (Set.singleton_subset_iff.mpr (e t).property.1)).2
  · intro t
    let z := (e t).val
    have dimension : affineDim (S t) = 0 := by
      rcases dimAtMost_zero_of_finite (Set.finite_singleton z) with empty | ⟨d,eq,le⟩
      · exact False.elim ((Set.singleton_nonempty z).ne_empty empty)
      · have : d = 0 := by omega
        simpa only [this,Nat.cast_zero] using eq
    refine ⟨0,∑ j ∈ Finset.range (2*n+1), (G).rank A ψ z j,dimension,?_,
      arithmeticSeed_pointEndomorphismData raw ι A ψ odd desc size nt z i (e t).property.2⟩
    intro w hw
    rw [Set.mem_singleton_iff.mp hw]

/-- The remaining geometric input concerns infinite parameter sets with
nonempty weight support in a degree allowed by the fibre dimension. -/
@[expose] def PositiveParameterTopWeightInput (H : EtaleData) : Prop :=
  ∀ b : ℕ, ∃ D : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n)
    (ψ : AddChar k ℂ) (i : ℕ), ringChar k ≠ 2 → ψ ≠ 1 → A.bounded b → A.definedOver →
    ∀ V : Set (Vec (Alg k) p), complexity V b → V.Infinite → i ≤ 2*n →
    (∃ z ∈ V, H.weightRank A ψ z i i ≠ 0) → (∀ z ∈ V, ∀ j > i, H.rank A ψ z j = 0) →
    TopWeightStrataOn H A ψ i V D

/-- The arithmetic seed supplies all zero-dimensional cases and all empty
supports of the original geometric input, including degrees above 2n. -/
theorem arithmeticSeed_geometricInput_of_positive (remaining : PositiveParameterTopWeightInput (G)) :
    TopWeightGeometricInput (G) := by
  intro b
  obtain ⟨D₀,finite⟩ := arithmeticSeed_finiteParameterStrata raw ι b
  obtain ⟨D₁,positive⟩ := remaining b
  refine ⟨max D₀ D₁,?_⟩
  intro k _ _ p n A ψ i odd nt size desc V cv cut
  change TopWeightStrataOn (G) A ψ i V _
  by_cases small : V.Finite
  · exact enlargeStrata (le_max_left ..) (finite k p n A ψ i odd nt size desc V cv (dimAtMost_zero_of_finite small))
  by_cases nonempty : ∃ z ∈ V, (G).weightRank A ψ z i i ≠ 0
  · obtain ⟨z,on,hit⟩ := nonempty
    obtain ⟨M,mult⟩ := arithmeticSeed_residueSpectrum raw ι A ψ odd desc size nt z
    have degree : i ≤ 2*n := by
      by_contra! high
      have zero := geometricGraphRanks_above_dimension raw ι A size z odd ψ
        ((affineDim_mono (Set.subset_univ (A.domain z))).trans_eq (affineDim_univ n)) high
      have noRoots := Multiset.card_eq_zero.mp ((M.card i).trans zero)
      exact hit ((mult i i).trans (by rw [noRoots]; rfl))
    exact enlargeStrata (le_max_right ..) (positive k p n A ψ i odd nt size desc V cv small degree ⟨z,on,hit⟩ cut)
  · exact emptyStrata _ nonempty

/-- Top-weight detection on the joint arithmetic realization from the remaining
positive-dimensional stratum construction and its original trace input. -/
theorem arithmeticSeed_detectTopWeight_of_positive (trace : Claim.traceAndWeights (G))
    (remaining : PositiveParameterTopWeightInput (G)) : Claim.detectTopWeight (G) :=
  detectTopWeight_of_endomorphismStrata (G) trace (arithmeticSeed_geometricInput_of_positive raw ι remaining)

end DimensionGrowth
