/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTraceBounds

/-! Extracting the top-weight part of the signed Frobenius trace on
one finite extension. The weight gap also applies in degree zero. -/

@[expose] public noncomputable section
open scoped BigOperators Classical ComplexConjugate
namespace DimensionGrowth

/-- The signed trace of precisely the weight-i summands in degree i. -/
def topWeightTrace (Q : ℝ) (i : ℕ) (A : Multiset ℂ) : ℂ :=
  (-1:ℂ)^i*(A.filter (fun α ↦ ‖α‖ = Q^((i:ℝ)/2))).sum

/-- The trace on the endomorphisms of the pure top piece: its
eigenvalues are the pairwise quotients of the retained eigenvalues. -/
def topWeightEndTrace (Q : ℝ) (i : ℕ) (A : Multiset ℂ) : ℂ :=
  let L := A.filter (fun α ↦ ‖α‖ = Q^((i:ℝ)/2))
  L.sum*(L.map (fun α ↦ α⁻¹)).sum

/-- For pure weight-i eigenvalues, conjugation equals inversion times
Q^i. Thus the squared absolute trace is Q^i times the End trace. -/
theorem topWeightTrace_normSq (Q : ℝ) (hQ : 0 < Q) (i : ℕ) (A : Multiset ℂ) :
    ((‖topWeightTrace Q i A‖^2:ℝ):ℂ) = (Q:ℂ)^i*topWeightEndTrace Q i A := by
  let L := A.filter (fun α ↦ ‖α‖ = Q^((i:ℝ)/2))
  have weight (x : ℂ) (hx : x ∈ L) : ‖x‖^2 = Q^i := by
    rw [(Multiset.mem_filter.mp hx).2,← Real.rpow_natCast (Q^((i:ℝ)/2)) 2,← Real.rpow_mul hQ.le]
    norm_num
  have bar (x : ℂ) (hx : x ∈ L) : conj x = (Q:ℂ)^i*x⁻¹ := by
    have pos : 0 < ‖x‖ := (Multiset.mem_filter.mp hx).2 ▸ Real.rpow_pos_of_pos hQ _
    rw [← div_eq_mul_inv]
    apply (eq_div_iff (norm_pos_iff.mp pos)).mpr
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,weight x hx,Complex.ofReal_pow]
  have sum : conj L.sum = (Q:ℂ)^i*(L.map (fun x ↦ x⁻¹)).sum := calc
    _ = (L.map (fun x ↦ conj x)).sum := map_multiset_sum _ _
    _ = (L.map (fun x ↦ (Q:ℂ)^i*x⁻¹)).sum := congrArg Multiset.sum (Multiset.map_congr rfl bar)
    _ = _ := Multiset.sum_map_mul_left
  change ((‖(-1:ℂ)^i*L.sum‖^2:ℝ):ℂ) = (Q:ℂ)^i*(L.sum*(L.map (fun x ↦ x⁻¹)).sum)
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,sum]
  ring

/-- Integral mixed weights give a gain of one full weight after
removing the weight-i part from the largest surviving degree. -/
theorem weightedFrobeniusTrace_error (I : Finset ℕ) (A : ℕ → Multiset ℂ) (i : ℕ)
    (Q : ℝ) (one : 1 ≤ Q) (outside : i ∉ I → A i = 0)
    (vanish : ∀ j ∈ I, i < j → A j = 0)
    (weights : ∀ j ∈ I, ∀ α ∈ A j, ∃ w : ℤ, w ≤ j ∧ ‖α‖ = Q^((w:ℝ)/2)) :
    ‖topWeightTrace Q i (A i) - ∑ j ∈ I, (-1:ℂ)^j*(A j).sum‖ ≤
      ((∑ j ∈ I, (A j).card:ℕ):ℝ)*Q^(((i:ℝ)-1)/2) := by
  let top (x : ℂ) := ‖x‖ = Q^((i:ℝ)/2)
  let rest (j : ℕ) := if j=i then (A j).filter (fun x ↦ ¬ top x) else A j
  have card (j : ℕ) : (rest j).card ≤ (A j).card := by
    by_cases h : j=i
    · simpa only [rest,ite_eq_left h] using Multiset.card_le_card (Multiset.filter_le (fun x ↦ ¬ top x) (A j))
    · simp [rest,h]
  have coeff (j) (hj : j ∈ I) (x) (hx : x ∈ rest j) : ‖x‖ ≤ Q^(((i:ℝ)-1)/2) := by
    by_cases eq : j=i
    · subst j
      have mem : x ∈ A i ∧ ¬top x := by simpa [rest] using hx
      obtain ⟨w,le,norm⟩ := weights i hj x mem.1
      have ne : w ≠ i := by rintro rfl; exact mem.2 (by simpa [top] using norm)
      rw [norm]
      apply Real.rpow_le_rpow_of_exponent_le one
      have low : w ≤ (i:ℤ)-1 := by omega
      have realLow : (w:ℝ) ≤ i-1 := by exact_mod_cast low
      linarith
    · have mem : x ∈ A j := by simpa [rest,eq] using hx
      have lt : j < i := by
        by_contra! ge
        rw [vanish j hj (by omega)] at mem
        exact Multiset.notMem_zero _ mem
      obtain ⟨w,le,norm⟩ := weights j hj x mem
      rw [norm]
      apply Real.rpow_le_rpow_of_exponent_le one
      have low : w ≤ (i:ℤ)-1 := by omega
      have realLow : (w:ℝ) ≤ i-1 := by exact_mod_cast low
      linarith
  have split : ∑ j ∈ I, (-1:ℂ)^j*(A j).sum =
      topWeightTrace Q i (A i)+∑ j ∈ I, (-1:ℂ)^j*(rest j).sum := calc
    _ = ∑ j ∈ I, ((if j=i then topWeightTrace Q i (A i) else 0)+(-1:ℂ)^j*(rest j).sum) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases eq : j=i
      · subst j
        simp only [rest,topWeightTrace,ite_eq_left (rfl : i=i),ite_true,← mul_add,← Multiset.sum_add]
        exact congrArg (fun m : Multiset ℂ ↦ (-1:ℂ)^i*m.sum) (Multiset.filter_add_not top (A i)).symm
      · simp [rest,eq]
    _ = _ := by
      by_cases hi : i ∈ I
      · simp [Finset.sum_add_distrib,hi]
      · simp [topWeightTrace,outside hi]
  rw [split]
  simp only [sub_add_cancel_left,norm_neg]
  calc
    _ ≤ ∑ j ∈ I, ‖(-1:ℂ)^j*(rest j).sum‖ := norm_sum_le ..
    _ ≤ ∑ j ∈ I, ((A j).card:ℝ)*Q^(((i:ℝ)-1)/2) := by
      apply Finset.sum_le_sum
      intro j hj
      simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      apply (norm_multiset_sum_le _).trans
      have lower := Multiset.sum_le_card_nsmul ((rest j).map norm) (Q^(((i:ℝ)-1)/2)) (by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
        exact coeff j hj x hx)
      apply lower.trans
      simp only [Multiset.card_map,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card j) (Real.rpow_nonneg (by linarith) _)
    _ = _ := by rw [Nat.cast_sum,Finset.sum_mul]

/-- Apply the weight-gap estimate directly to the original extension
sum with its trace-induced character and its actual compact stalk ranks.
The constant is the total stalk rank at this point. -/
theorem extensionSum_topWeight_error (H : EtaleData) (trace : Claim.traceAndWeights H)
    {k : Type} [Field k] [Fintype k] {p n : ℕ} (A : Phase k p n) (ψ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (defined : A.definedOver) (bounded : ∃ b, A.bounded b) (nontriv : ψ ≠ 1)
    {E : Type} [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
    (ι : E →ₐ[k] Alg k) (z : Vec E p) (i : ℕ)
    (cutoff : ∀ j > i, H.rank A ψ (extendVec ι.toRingHom z) j = 0) :
    ‖topWeightTrace (residueSize E) i (H.eigenvalues A ψ ι z i) - extensionSum A ι ψ z‖ ≤
      ((∑ j ∈ Finset.range (2*n+1), H.rank A ψ (extendVec ι.toRingHom z) j:ℕ):ℝ)*
      residueSize E^(((i:ℝ)-1)/2) := by
  obtain ⟨deg,formula⟩ := trace k p n A ψ odd defined bounded nontriv E ι z
  have card (j : ℕ) := (deg j).1
  rw [formula]
  simp_rw [← card]
  have one : 1 ≤ residueSize E := by
    change 1 ≤ ((Fintype.card E:ℕ):ℝ)
    exact_mod_cast Fintype.card_pos (α := E)
  apply weightedFrobeniusTrace_error _ _ _ _ one
  · intro hi
    have large : 2*n < i := by simpa [Finset.mem_range] using hi
    exact Multiset.card_eq_zero.mp ((deg i).1.trans ((deg i).2.2.2 large))
  · intro j _ hj
    exact Multiset.card_eq_zero.mp ((deg j).1.trans (cutoff j hj))
  · exact fun j _ ↦ (deg j).2.1

end DimensionGrowth
