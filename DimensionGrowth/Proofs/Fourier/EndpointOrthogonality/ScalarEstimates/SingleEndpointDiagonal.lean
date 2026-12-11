/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointOrthogonality

/-! The single Fourier transform for an adapted frame over the residue
field. Both the geometric support complexity and the norm constant are
selected before the finite field, the open mask, and the equation. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

theorem endpointPhaseSum_le_card {k : Type} [Field k] [Fintype k] {m : ℕ}
    (ψ : AddChar k ℂ) (S : Set (Vec k m)) (g : Vec k m → k) : ‖phaseSum ψ S g‖ ≤ (S.ncard:ℝ) := by
  classical
  apply (norm_sum_le ..).trans
  let A := (Set.toFinite S).toFinset
  have mem (x) : x ∈ S ↔ x ∈ A := (Set.Finite.mem_toFinset (Set.toFinite S)).symm
  have bound (x : Vec k m) : ‖if x ∈ S then ψ (g x) else 0‖ = if x ∈ A then (1:ℝ) else 0 := by
    by_cases h : x ∈ S <;> simp [h,←mem]
  simp only [bound,Finset.sum_boole]
  have eq : Finset.univ.filter (fun x ↦ x ∈ A) = A := by ext x; simp
  rw [eq,Set.ncard_eq_toFinset_card S]

theorem fourNormalSingle_rationalFrame (f b : ℕ) :
    ∃ (C : ℝ) (b' : ℕ), ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k (f+4) f 4)
      (e : Vec k (f+4) ≃ₗ[k] (Vec k f × Vec k 4)) (ψ : AddChar k ℂ),
      endpointFrameOver E e → ψ ≠ 1 → complexity E.openSet b →
      (∀ v, dimAtMost (singleEndpointIncidence E v) 2) →
      ∃ S : Set (Vec (Alg k) (f+4)), complexity S b' ∧ codimAtLeast S (f-4) ∧
      ∀ l : Vec k (f+4), ‖E.original ψ 0 l false‖ ≤ C*residueSize k^(f+1) ∧
        (¬ geomGrid S l → E.original ψ 0 l false = 0) := by
  obtain ⟨A,complex⟩ := singleEndpointIncidence_complexity (f+4) f 4 b
  obtain ⟨C,count⟩ := finiteFieldConstructible_count A (4+1)
  obtain ⟨B,support⟩ := singleEndpoint_supportGeometry f 4
  refine ⟨C,B,?_⟩
  intro k _ _ E e ψ over hψ mask dim
  obtain ⟨S,hS,cod,keep⟩ := support k E
  refine ⟨S,hS,cod,?_⟩
  intro l
  let ι := algebraMap k (Alg k)
  let V := normalCovector E.frame (extendVec ι l)
  let X := singleEndpointIncidence E V
  let T := {x : Vec k (4+1) | geomGrid X x}
  obtain ⟨g,formula⟩ := rationalEndpointFrame_orthogonality E e over ψ hψ l
  have h : (T.ncard:ℝ) ≤ C*residueSize k^2 := (count k X 2 (complex k E mask V) (dim V)).2
  have amp := (endpointPhaseSum_le_card ψ T g).trans h
  have q : 0 < residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · rw [formula,norm_mul,norm_div,norm_pow,Complex.norm_natCast]
    change (residueSize k^f/residueSize k) * ‖phaseSum ψ T g‖ ≤ _
    apply (mul_le_mul_of_nonneg_left amp (div_nonneg (pow_nonneg q.le _) q.le)).trans
    exact le_of_eq (by field_simp; ring)
  · intro outside
    have empty : T = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact outside (keep _ ⟨extendVec ι x,hx⟩)
    rw [formula]
    change _ * phaseSum ψ T g = 0
    simp [empty,phaseSum]

end DimensionGrowth
