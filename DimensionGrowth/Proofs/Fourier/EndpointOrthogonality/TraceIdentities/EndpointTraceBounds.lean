/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Sources
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-! Two steps in the geometric orthogonality argument. Translation invariance
of compact cohomology on the Artin–Schreier cover kills the nontrivial character
component. On the original finite field a degree cutoff gives a trace bound
by weights and total Betti numbers. These statements do not assume that a
geometric change of coordinates commutes with Frobenius. -/

public noncomputable section
open scoped BigOperators
namespace DimensionGrowth

/-- A nonzero linear phase on a group of translations contributes no
character component to a representation on which translations act trivially. -/
theorem linearPhase_translationEigenspace {k L V W : Type*} [Field k] [Field L]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module L W]
    (ψ : AddChar k L) (hψ : ψ ≠ 1) (F : V →ₗ[k] k) (hn : F ≠ 0)
    (ρ : Multiplicative V →* Module.End L W) (trivial : ∀ g v, ρ g v = v) :
    (⨅ x : V, Module.End.eigenspace (ρ (Multiplicative.ofAdd x)) (ψ (F x))) = ⊥ := by
  obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp hψ
  obtain ⟨x,hx⟩ := (LinearMap.surjective_iff_ne_zero.mpr hn) a
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  simp only [Submodule.mem_iInf,Module.End.mem_eigenspace_iff] at hv
  have eigen := hv x
  have scalar : ψ a • v = v := by simpa only [hx,trivial] using eigen.symm
  have zero : (ψ a-1) • v = 0 := by rw [sub_smul,one_smul,scalar,sub_self]
  exact (smul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr ha)

/-- A signed Frobenius trace cut off in degree u has size bounded by
the total multiplicity times Q^(u/2), also when the surviving trace is in
degree zero. The weights may be negative. -/
theorem weightedFrobeniusTrace_bound (I : Finset ℕ) (A : ℕ → Multiset ℂ)
    (Q : ℝ) (hQ : 1 ≤ Q) (u : ℕ)
    (cutoff : ∀ i ∈ I, u < i → A i = 0)
    (weight : ∀ i ∈ I, ∀ α ∈ A i, ∃ w : ℤ, w ≤ i ∧ ‖α‖ = Q^((w:ℝ)/2)) :
    ‖∑ i ∈ I, (-1:ℂ)^i * (A i).sum‖ ≤
      ((∑ i ∈ I, (A i).card : ℕ) : ℝ) * Q^((u:ℝ)/2) := by
  have term (i) (hi : i ∈ I) : ‖(A i).sum‖ ≤ ((A i).card:ℝ) * Q^((u:ℝ)/2) := by
    by_cases small : i ≤ u
    · apply (norm_multiset_sum_le _).trans
      have le := Multiset.sum_le_card_nsmul ((A i).map norm) (Q^((u:ℝ)/2)) (by
        intro x hx
        obtain ⟨α,hα,rfl⟩ := Multiset.mem_map.mp hx
        obtain ⟨w,hw,bound⟩ := weight i hi α hα
        rw [bound]
        apply Real.rpow_le_rpow_of_exponent_le hQ
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact_mod_cast hw.trans (by exact_mod_cast small : (i:ℤ) ≤ u))
      simpa using le
    · simp [cutoff i hi (by omega)]
  calc
    _ ≤ ∑ i ∈ I, ‖(-1:ℂ)^i * (A i).sum‖ := norm_sum_le .. 
    _ ≤ ∑ i ∈ I, ((A i).card:ℝ) * Q^((u:ℝ)/2) :=
      Finset.sum_le_sum fun i hi ↦ by simpa using term i hi
    _ = _ := by rw [Nat.cast_sum,Finset.sum_mul]

/-- Trace and weights on the original coordinates consume a geometric
rank cutoff. Vanishing of *all* ranks gives exact zero, including degree zero. -/
theorem extensionSum_of_geometricRank (H : EtaleData) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H) (b : ℕ) :
    ∃ C p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n)
      (ψ : AddChar k ℂ), p₀ < ringChar k → ringChar k ≠ 2 → A.definedOver → A.bounded b → ψ ≠ 1 →
      ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
        (ι : E →ₐ[k] Alg k) (z : Vec E p), let z' := extendVec ι.toRingHom z
        (∀ u : ℕ, (∀ i > u, H.rank A ψ z' i = 0) →
          ‖extensionSum A ι ψ z‖ ≤ C * residueSize E^((u:ℝ)/2)) ∧
        ((∀ i, H.rank A ψ z' i = 0) → extensionSum A ι ψ z = 0) := by
  obtain ⟨C,p₀,hC⟩ := betti b
  refine ⟨C,p₀,?_⟩
  intro k _ _ p n A ψ good odd defined bounded nontriv E _ _ _ _ ι z z'
  obtain ⟨degree,formula⟩ := trace k p n A ψ odd defined ⟨b,bounded⟩ nontriv E ι z
  have emptyOf (i : ℕ) (rank : H.rank A ψ z' i = 0) : H.eigenvalues A ψ ι z i = 0 :=
    Multiset.card_eq_zero.mp ((degree i).1.trans rank)
  rw [formula]
  constructor
  · intro u cutoff
    have one : 1 ≤ residueSize E := by
      change 1 ≤ ((Fintype.card E:ℕ):ℝ)
      exact_mod_cast Fintype.card_pos (α := E)
    apply (weightedFrobeniusTrace_bound _ _ _ one u
      (fun i _ hi ↦ emptyOf i (cutoff i hi)) (fun i _ ↦ (degree i).2.1)).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
    exact_mod_cast (show ∑ i ∈ Finset.range (2*n+1), (H.eigenvalues A ψ ι z i).card ≤ C by
      simpa only [fun i ↦ (degree i).1] using (hC k p n A ψ good bounded nontriv z').1)
  · intro zero
    simp [fun i ↦ emptyOf i (zero i)]

end DimensionGrowth
