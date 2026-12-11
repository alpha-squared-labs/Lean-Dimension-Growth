/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointSplitScalarTrace

/-! Geometric endpoint orthogonality for every descended adapted frame. The only cohomological
inputs are the original trace-and-weight and uniform Betti statements. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth

theorem splitEndpointOrthogonality (H : EtaleData) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H) (b : ℕ) :
    ∃ (p₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (n f t : ℕ) (E : Endpoint k n f t) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)),
      endpointFrameOver E e → n ≤ b → complexity E.openSet b →
      ∀ (ψ : AddChar k ℂ) (h l : Vec k n) (pair : Bool) (u : ℕ), ψ ≠ 1 →
      (∀ i > u, H.rank (E.reduced h l pair) ψ 0 i = 0) →
      ‖E.original ψ h l pair‖ ≤ C * residueSize k ^ ((f:ℝ) - (if pair then 2 else 1) + u/2) := by
  choose B bounded using fun n f t ↦ Endpoint.reduced_bounded n f t b
  let dims := Finset.range (b+1)
  let cap := dims.sup fun n ↦ dims.sup fun f ↦ dims.sup (B n f)
  obtain ⟨C,p₀,estimate⟩ := extensionSum_of_geometricRank H trace betti cap
  refine ⟨max 2 p₀,(C+1:ℕ),by positivity,?_⟩
  intro k _ _ good n f t E e over nb mask ψ h l pair u nt cutoff
  let R := E.reduced h l pair
  let ι := Algebra.ofId k (Alg k)
  have dim := e.finrank_eq
  simp only [Module.finrank_prod,Module.finrank_fin_fun] at dim
  have member (m : ℕ) (le : m≤b) : m ∈ dims := Finset.mem_range.mpr (by omega)
  have le : B n f t ≤ cap := (Finset.le_sup (f:=B n f) (member t (by omega))).trans
    ((Finset.le_sup (f:=fun f ↦ dims.sup (B n f)) (member f (by omega))).trans
      (Finset.le_sup (f:=fun n ↦ dims.sup fun f ↦ dims.sup (B n f)) (member n nb)))
  obtain ⟨D,V,U,rest⟩ := bounded n f t k E h l pair mask
  have size : R.bounded cap := ⟨D.enlarge le,V.enlarge le,U.enlarge le,rest⟩
  have odd : ringChar k ≠ 2 := ne_of_gt ((le_max_left 2 p₀).trans_lt good)
  have bound := (estimate k 0 (t+2) R ψ ((le_max_right ..).trans_lt good) odd
    (E.reduced_definedOver h l pair e over) size nt k ι 0).1 u
    (by simpa only [show extendVec ι.toRingHom (0 : Vec k 0) = 0 from Subsingleton.elim ..] using cutoff)
  let q := residueSize k
  have pos : 0 < q := by dsimp [q,residueSize]; positivity
  let normDegree : ℤ := if pair then -2 else -1
  have normFactor : ‖(Fintype.card k : ℂ)^normDegree‖ = q^(normDegree:ℝ) := by
    rw [norm_zpow,Real.rpow_intCast]; simp [q,residueSize]
  have freeFactor : ‖(Fintype.card k : ℂ)^f‖ = q^(f:ℝ) := by
    rw [norm_pow,Real.rpow_natCast]; simp [q,residueSize]
  rw [E.originalScalarPhase_trace,E.splitScalarTrace e over h l pair ψ nt,norm_mul,norm_mul,normFactor,freeFactor]
  calc
    _ ≤ q^(normDegree:ℝ) * (q^(f:ℝ) * (C * q^((u:ℝ)/2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound (Real.rpow_nonneg pos.le _))
        (Real.rpow_nonneg pos.le _)
    _ = C * (q^(normDegree:ℝ) * q^(f:ℝ) * q^((u:ℝ)/2)) := by ring
    _ = C * q^((f:ℝ) - (if pair then 2 else 1) + (u:ℝ)/2) := by
      rw [←Real.rpow_add pos,←Real.rpow_add pos]
      congr 2
      cases pair <;> simp [normDegree] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ C) (Real.rpow_nonneg pos.le _)

end DimensionGrowth
