/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightEndomorphismPowers

/-! A sum of actual curve Euler traces gives the normalized End datum
when the top roots have Tate radius and at least one top root occurs. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth
set_option autoImplicit false

private theorem sum_rootCopies (s : Multiset ℂ) (N : ℕ) :
    (∑ z : s, (z:ℂ)^N) = (s.map (·^N)).sum := by
  rw [Finset.sum_eq_multiset_sum]
  exact congrArg Multiset.sum (Multiset.map_univ s (·^N))

/-- A finite sum of compact curve contributions supplies the dimension-one
End moment. All positive multiplicities and the signs in H¹ are preserved. -/
theorem topWeightEndomorphismData_of_curveMomentPowers {k : Type} [Field k] [Fintype k] {p n : ℕ}
    (H : EtaleData) (A : Phase k p n) (ψ : AddChar k ℂ) (i : ℕ) (S : Set (Vec (Alg k) p))
    (F : ℕ → TopWeightExtension k) (Q : ℝ) (pos : 0 < Q)
    (size : ∀ N, 0 < N → residueSize (F N).carrier = Q^N) {J : Type} [Fintype J]
    (hi lo : J → Multiset ℂ) (top : ∀ j z, z ∈ hi j → ‖z‖ = Q)
    (small : ∀ j z, z ∈ lo j → ‖z‖ < Q) (hit : ∃ j z, z ∈ hi j)
    (trace : ∀ N, 0 < N → ∑ x ∈ (F N).points S, (F N).endTrace H A ψ i x =
      ∑ j : J, (((hi j).map (·^N)).sum - ((lo j).map (·^N)).sum)) :
    Nonempty (TopWeightEndomorphismData H A ψ i 1 S) := by
  let U := Σ j : J, (hi j).ToType
  let L := Σ j : J, (lo j).ToType
  let z : U ⊕ L → ℂ := Sum.elim (fun t ↦ t.2.1) (fun t ↦ t.2.1)
  let c : U ⊕ L → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have normU (t : U) : ‖t.2.1‖ = Q := top _ _ (Multiset.count_pos.mp (Nat.zero_lt_of_lt t.2.2.isLt))
  have normL (t : L) : ‖t.2.1‖ < Q := small _ _ (Multiset.count_pos.mp (Nat.zero_lt_of_lt t.2.2.isLt))
  have found : ∃ t, ‖z t‖ = Q := by
    obtain ⟨j,α,hα⟩ := hit
    let t : U := ⟨j,(hi j).mkToType α ⟨0,Multiset.count_pos.mpr hα⟩⟩
    exact ⟨Sum.inl t,normU t⟩
  have bd (v : U ⊕ L) : ‖z v‖ ≤ Q := by cases v with
    | inl u => exact (normU u).le
    | inr l => exact (normL l).le
  have sign (v : U ⊕ L) : ‖z v‖ = Q → c v = 1 := by cases v with
    | inl _ => exact fun _ ↦ rfl
    | inr l => exact fun h ↦ ((normL l).ne h).elim
  obtain ⟨u,e,v,r,b,lt,eq⟩ := normalizeEndomorphismPowers z c Q pos bd found sign
  have base : residueSize (F 1).carrier = Q := by simpa only [pow_one] using size 1 Nat.one_pos
  refine ⟨⟨F,fun N hN ↦ base ▸ size N hN,u,e,v,r,b,lt,?_⟩⟩
  intro N hN
  rw [trace N hN,size N hN,Complex.ofReal_pow,pow_one,← eq N,Fintype.sum_sum_type,
    Fintype.sum_sigma,Fintype.sum_sigma,Finset.sum_sub_distrib]
  simp only [c,z,Sum.elim_inl,Sum.elim_inr,one_mul,neg_one_mul,Finset.sum_neg_distrib,
    sum_rootCopies,sub_eq_add_neg]

end DimensionGrowth
