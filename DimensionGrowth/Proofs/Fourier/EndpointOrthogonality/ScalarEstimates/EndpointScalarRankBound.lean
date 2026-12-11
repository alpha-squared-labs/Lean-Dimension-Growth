/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOriginalScalars

/-! Recover the `Claim.nonsplitOrthogonality` estimate from a cutoff on the original phase. All
trace and weight estimates take place over the original residue field. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth

/-- A shift by twice the dimension of the free space on bounded constructible
endpoints. The ranks are taken on geometric stalks. -/
def EndpointFreeRankShift (H : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (n f t : ℕ) (E : Endpoint k n f t)
    (h l : Vec k n) (pair : Bool) (ψ : AddChar k ℂ), ringChar k ≠ 2 → ψ ≠ 1 →
    (∃ b, complexity E.openSet b) → ∀ i,
      H.rank (E.originalScalarPhase h l pair) ψ 0 (2*f+i) = H.rank (E.reduced h l pair) ψ 0 i

/-- The trace and uniform Betti bounds require only high-degree vanishing on
the original ground-field phase at the given endpoint. -/
theorem nonsplitOrthogonality_at_originalCutoffs (H : EtaleData) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H) (b : ℕ) :
    ∃ (p₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (k : Type) [Field k] [Fintype k],
      p₀ < ringChar k → ∀ (n f t : ℕ) (E : Endpoint k n f t), n ≤ b → complexity E.openSet b →
      ∀ (ψ : AddChar k ℂ) (h l : Vec k n) (pair : Bool) (u : ℕ), ψ ≠ 1 →
        (ringChar k ≠ 2 → ∀ i > 2*f+u, H.rank (E.originalScalarPhase h l pair) ψ 0 i = 0) →
        ‖E.original ψ h l pair‖ ≤ C * residueSize k ^ ((f:ℝ) - (if pair then 2 else 1) + u/2) := by
  choose B bounded using fun n ↦ Endpoint.originalScalarPhase_bounded n b
  let cap := (Finset.range (b+1)).sup B
  obtain ⟨C,p₀,estimate⟩ := extensionSum_of_geometricRank H trace betti cap
  refine ⟨max 2 p₀,(C+1:ℕ),by positivity,?_⟩
  intro k _ _ good n f t E arity mask ψ h l pair u nontriv cutoff
  let A := E.originalScalarPhase h l pair
  let ι := Algebra.ofId k (Alg k)
  have odd : ringChar k ≠ 2 := ne_of_gt ((le_max_left 2 p₀).trans_lt good)
  have le : B n ≤ cap := Finset.le_sup (f:=B) (Finset.mem_range.mpr (by omega : n<b+1))
  obtain ⟨D,V,U,rest⟩ := bounded n k f t E h l pair mask
  have size : A.bounded cap := ⟨D.enlarge le,V.enlarge le,U.enlarge le,rest⟩
  have bound := (estimate k 0 (2+n) A ψ ((le_max_right ..).trans_lt good) odd
    (E.originalScalarPhase_definedOver h l pair) size nontriv k ι 0).1
  have par : extendVec ι.toRingHom (0 : Vec k 0) = 0 := Subsingleton.elim ..
  have vanished (i : ℕ) (hi : 2*f+u < i) : H.rank A ψ (extendVec ι.toRingHom 0) i=0 := by
    rw [par]
    exact cutoff odd i hi
  have estimateA := bound (2*f+u) vanished
  let q := residueSize k
  have pos : 0 < q := by dsimp [q,residueSize]; positivity
  let normDegree : ℤ := if pair then -2 else -1
  have normFactor : ‖(Fintype.card k : ℂ)^normDegree‖ = q^(normDegree:ℝ) := by
    rw [norm_zpow,Real.rpow_intCast]
    simp [q,residueSize]
  rw [E.originalScalarPhase_trace,norm_mul,normFactor]
  calc
    _ ≤ q^(normDegree:ℝ) * (C * q^(((2*f+u:ℕ):ℝ)/2)) :=
      mul_le_mul_of_nonneg_left estimateA (Real.rpow_nonneg pos.le _)
    _ = C * q^((f:ℝ)-(if pair then 2 else 1)+(u:ℝ)/2) := by
      rw [mul_left_comm,←Real.rpow_add pos]
      congr 2
      cases pair <;> simp [normDegree] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ C)
      (Real.rpow_nonneg pos.le _)

/-- The characteristic threshold and constant are uniform before specifying
the endpoint. Only a rank shift for this endpoint and this character is needed. -/
theorem nonsplitOrthogonality_at_shiftedEndpoints (H : EtaleData) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H) (b : ℕ) :
    ∃ (p₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (k : Type) [Field k] [Fintype k],
      p₀ < ringChar k → ∀ (n f t : ℕ) (E : Endpoint k n f t), n ≤ b → complexity E.openSet b →
      ∀ (ψ : AddChar k ℂ) (h l : Vec k n) (pair : Bool) (u : ℕ), ψ ≠ 1 →
        (ringChar k ≠ 2 → ∀ q, H.rank (E.originalScalarPhase h l pair) ψ 0 (2*f+q) =
          H.rank (E.reduced h l pair) ψ 0 q) →
        (∀ i > u, H.rank (E.reduced h l pair) ψ 0 i = 0) →
        ‖E.original ψ h l pair‖ ≤ C * residueSize k ^ ((f:ℝ) - (if pair then 2 else 1) + u/2) := by
  obtain ⟨p,C,pos,bound⟩ := nonsplitOrthogonality_at_originalCutoffs H trace betti b
  refine ⟨p,C,pos,?_⟩
  intro k _ _ good n f t E arity size ψ h l pair u nt shift cutoff
  apply bound k good n f t E arity size ψ h l pair u nt
  intro odd i hi
  have eq := shift odd (i-2*f)
  rw [show 2*f+(i-2*f)=i by omega] at eq
  exact eq.trans (cutoff _ (by omega))

end DimensionGrowth
