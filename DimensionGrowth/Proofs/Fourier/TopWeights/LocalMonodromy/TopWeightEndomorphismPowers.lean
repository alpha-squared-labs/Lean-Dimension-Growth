/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightStratification
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalPowerSums

/-! The alternating power sums of the compact Frobenius on a dimension-`a`
endomorphism system give the normalized unit and strictly smaller terms in
`Claim.detectTopWeight`. Every root is counted with its algebraic multiplicity. -/
public noncomputable section
open scoped Classical BigOperators
namespace DimensionGrowth
set_option autoImplicit false

/-- Normalize a finite signed Frobenius power sum when every boundary root has coefficient one. -/
theorem normalizeEndomorphismPowers {T : Type} [Fintype T] (z c : T → ℂ)
    (R : ℝ) (pos : 0 < R) (bd : ∀ t, ‖z t‖ ≤ R) (hit : ∃ t, ‖z t‖ = R)
    (sign : ∀ t, ‖z t‖ = R → c t = 1) :
    ∃ (u : ℕ) (v : Fin (u+1) → Circle) (l : ℕ) (s b : Fin l → ℂ),
      (∀ y, ‖s y‖ < 1) ∧ ∀ m : ℕ, (∑ t, c t * (z t)^m) =
        (R:ℂ)^m * ((∑ y, (v y:ℂ)^m) + ∑ y, b y * (s y)^m) := by
  let P := fun t ↦ ‖z t‖ = R
  let U := {t // P t}
  let L := {t // ¬ P t}
  obtain ⟨t,ht⟩ := hit
  have : Nonempty U := ⟨⟨t,ht⟩⟩
  obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := U)).ne'
  let e : Fin (u+1) ≃ U := (Fintype.equivFinOfCardEq hu).symm
  let f := (Fintype.equivFin L).symm
  let w := fun t ↦ z t / (R : ℂ)
  have normw (t) : ‖w t‖ = ‖z t‖ / R := by
    simp [w,Real.norm_eq_abs,abs_of_pos pos]
  let units : U → Circle := fun t ↦ ⟨w t.val, mem_sphere_zero_iff_norm.mpr
    (by rw [normw,show ‖z t.val‖ = R from t.property,div_self pos.ne'])⟩
  refine ⟨u,fun y ↦ units (e y),Fintype.card L,fun y ↦ w (f y).val,fun y ↦ c (f y).val,?_,?_⟩
  · intro y
    rw [normw,div_lt_one pos]
    exact lt_of_le_of_ne (bd _) (f y).property
  · intro m
    let term := fun t ↦ c t * (w t)^m
    have eqU : (∑ y, ((units (e y):Circle):ℂ)^m) = ∑ t : U, term t.val := by
      rw [Equiv.sum_comp e (fun y ↦ ((units y:Circle):ℂ)^m)]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [term,sign t.val t.property,units]
    have eqL := Equiv.sum_comp f (fun y ↦ term y.val)
    change (∑ t, c t * (z t)^m) = (R:ℂ)^m * ((∑ y, ((units (e y):Circle):ℂ)^m) + ∑ y, term (f y).val)
    rw [eqU,eqL,Fintype.sum_subtype_add_sum_subtype P term,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have nz : (R:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    simp [term,w,div_pow,field]

private theorem multiset_sum_index (s : Multiset ℂ) (m : ℕ) :
    (s.map (·^m)).sum = ∑ j : Fin s.toList.length, (s.toList[j.val])^m := by
  rw [← Multiset.sum_map_toList,← List.sum_ofFn,List.ofFn_getElem_eq_map s.toList (fun z : ℂ ↦ z^m)]

/-- A weight-zero compact spectrum with the Tate eigenvalue in top degree
and a trace formula for every extension supplies all of the spectral fields
of `TopWeightEndomorphismData`. -/
theorem topWeightEndomorphismData_of_compactPowers {k : Type} [Field k] [Fintype k] {p n : ℕ}
    (H : EtaleData) (A : Phase k p n) (ψ : AddChar k ℂ) (i a : ℕ) (S : Set (Vec (Alg k) p))
    (F : ℕ → TopWeightExtension k)
    (card : ∀ m, 0 < m → residueSize (F m).carrier = (residueSize (F 1).carrier)^m)
    (s : ℕ → Multiset ℂ)
    (weights : ∀ r ≤ 2*a, ∀ α ∈ s r, ∃ w : ℤ, w ≤ r ∧ ‖α‖ = (residueSize (F 1).carrier)^((w:ℝ)/2))
    (tate : ((residueSize (F 1).carrier:ℂ)^a) ∈ s (2*a))
    (trace : ∀ m, 0 < m → ∑ x ∈ (F m).points S, (F m).endTrace H A ψ i x = Deligne.alternatingRootPowers a m s) :
    Nonempty (TopWeightEndomorphismData H A ψ i a S) := by
  let Q := residueSize (F 1).carrier
  have hQ : 1 < Q := by
    change 1 < ((Fintype.card (F 1).carrier:ℕ):ℝ)
    exact_mod_cast (Fintype.one_lt_card (α := (F 1).carrier))
  have hQpos : 0 < Q := lt_trans zero_lt_one hQ
  let T := Σ r : Fin (2*a+1), Fin (s r).toList.length
  let z : T → ℂ := fun t ↦ (s t.1).toList[t.2.val]
  let c : T → ℂ := fun t ↦ (-1:ℂ) ^ t.1.val
  have mem (t : T) : z t ∈ s t.1 := Multiset.mem_toList.mp (List.getElem_mem ..)
  have wt (t : T) := weights t.1 (by omega) (z t) (mem t)
  have bd (t : T) : ‖z t‖ ≤ Q^a := by
    obtain ⟨w,hw,e⟩ := wt t
    rw [e,← Real.rpow_natCast Q a]
    apply Real.rpow_le_rpow_of_exponent_le hQ.le
    have degree : (t.1.val : ℤ) ≤ 2 * (a : ℤ) := by have := t.1.isLt; omega
    have h : (w : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hw.trans degree
    linarith
  have sign (t : T) (eq : ‖z t‖ = Q^a) : c t = 1 := by
    obtain ⟨w,hw,e⟩ := wt t
    rw [e,← Real.rpow_natCast Q a] at eq
    have ex := (Real.strictMono_rpow_of_base_gt_one hQ).injective eq
    have top : t.1.val = 2*a := by
      have h : (w : ℝ) = 2*(a:ℝ) := by linarith
      have hi : w = 2*(a:ℤ) := by exact_mod_cast h
      have := t.1.isLt
      omega
    simp [c,top]
  have hit : ∃ t : T, ‖z t‖ = Q^a := by
    obtain ⟨b,hb,eb⟩ := List.getElem_of_mem (Multiset.mem_toList.mpr tate)
    refine ⟨⟨⟨2*a,by omega⟩,⟨b,hb⟩⟩,?_⟩
    change ‖(s (2*a)).toList[b]‖ = _
    rw [eb,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hQpos]
  obtain ⟨u,v,l,small,co,strict,power⟩ := normalizeEndomorphismPowers z c (Q^a) (pow_pos hQpos _) bd hit sign
  refine ⟨⟨F,card,u,v,l,small,co,strict,?_⟩⟩
  intro m hm
  rw [trace m hm,card m hm]
  have sumEq : Deligne.alternatingRootPowers a m s = ∑ t : T, c t * (z t)^m := by
    rw [Deligne.alternatingRootPowers,← Fin.sum_univ_eq_sum_range,Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [multiset_sum_index,Finset.mul_sum]
  rw [sumEq,power]
  push_cast
  rw [← pow_mul,← pow_mul,Nat.mul_comm a m]

end DimensionGrowth
