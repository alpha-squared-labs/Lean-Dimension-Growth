/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeMinima
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Dyadic packing in the original number-field lattice. At each division
by two, only the rank spanned by actual differences enters the number of
residue classes. The centre of the affine translate is arbitrary. -/

public noncomputable section
open NumberField
open scoped BigOperators

namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private def dyadicProduct (U : Submodule K (Vec K n)) (s : ℕ) : ℕ :=
  ∏ j ∈ Finset.range s, 2^(Module.finrank ℚ K * Module.finrank K
    (integralBoxSpan U (((2:ℝ)^(j+1))^(Module.finrank ℚ K))))

/-- An injectively indexed set with all pairwise differences in U and
archimedean diameter strictly less than 2ˢ. The equality case is kept
outside each scale so diameter below one contains at most one point. -/
private theorem dyadicPacking (U : Submodule K (Vec K n)) (s : ℕ) :
    ∀ {I : Type} [Fintype I] (z : I → Fin n → 𝓞 K), Function.Injective z →
      (∀ i j, (fun k ↦ ((z i k : K)-(z j k : K))) ∈ U) →
      (∀ i j k (v : InfinitePlace K), v ((z i k : K)-(z j k : K)) < (2:ℝ)^s) →
      Fintype.card I ≤ dyadicProduct U s := by
  classical
  induction s with
  | zero =>
    intro I _ z inj _ diam
    change Fintype.card I ≤ ∏ _j ∈ Finset.range 0, _
    rw [Finset.prod_range_zero]
    apply Fintype.card_le_one_iff.mpr
    intro i j
    apply inj
    funext k
    by_contra ne
    obtain ⟨v,hv⟩ := integer_has_large_place (sub_ne_zero.mpr ne)
    exact (by simpa using diam i j k v : v ((z i k : K)-(z j k : K)) < 1).not_ge hv
  | succ s ih =>
    intro I _ z inj direction diam
    cases isEmpty_or_nonempty I with
    | inl empty => simp
    | inr nonempty =>
      let i₀ : I := nonempty.some
      let d := Module.finrank ℚ K
      let W := integralBoxSpan U (((2:ℝ)^(s+1))^d)
      let L := integralSubspace W
      let lift (i : I) : L := ⟨z i-z i₀,Submodule.subset_span
        ⟨direction i i₀,fun k ↦ (z i k-z i₀ k).property,fun k v ↦
          pow_le_pow_left₀ (apply_nonneg v _) (diam i i₀ k v).le d⟩⟩
      let N := (nsmulAddMonoidHom (α := L) 2).range
      let key (i : I) : L ⧸ N := QuotientAddGroup.mk (lift i)
      have rankBound : Nat.card (L ⧸ N) ≤ 2^(d * Module.finrank K W) := by
        change N.index ≤ _
        rw [show N.index = 2^Module.finrank ℤ L from AddSubgroup.index_range_nsmul L 2]
        exact Nat.pow_le_pow_right (by decide) (integralSubspace_rank_le W)
      have finite : Finite (L ⧸ N) := Nat.finite_of_card_ne_zero (by
        change N.index ≠ 0
        rw [show N.index = 2^Module.finrank ℤ L from AddSubgroup.index_range_nsmul L 2]
        positivity)
      let := Fintype.ofFinite (L ⧸ N)
      have fibre (q : L ⧸ N) : Fintype.card {i // key i = q} ≤ dyadicProduct U s := by
        let F := {i // key i = q}
        cases isEmpty_or_nonempty F with
        | inl empty => exact (Fintype.card_eq_zero (α := F)).le.trans (Nat.zero_le _)
        | inr ne =>
          let b : F := ne.some
          have half (i : F) : ∃ y : L, 2 • y = lift i.val-lift b.val :=
            QuotientAddGroup.eq_iff_sub_mem.mp (i.property.trans b.property.symm)
          choose y hy using half
          let w (i : F) := (y i).val
          have eq (i : F) (k : Fin n) : 2*w i k = z i.val k-z b.val k := by
            have t := congrFun (congrArg Subtype.val (hy i)) k
            change (2:ℕ) • w i k = (z i.val k-z i₀ k)-(z b.val k-z i₀ k) at t
            simpa only [two_nsmul,two_mul,sub_sub_sub_cancel_right] using t
          have eqK (i j : F) (k : Fin n) :
              2*((w i k : K)-(w j k : K)) = (z i.val k : K)-(z j.val k : K) := by
            have v (l : F) : 2*(w l k : K) = (z l.val k : K)-(z b.val k : K) := by
              simpa only [map_mul,map_sub,map_ofNat,RingOfIntegers.coe_eq_algebraMap] using
                congrArg (algebraMap (𝓞 K) K) (eq l k)
            linear_combination v i - v j
          apply ih w
          · intro i j h
            apply Subtype.ext
            apply inj
            funext k
            have e : z i.val k-z b.val k = z j.val k-z b.val k := by rw [← eq,← eq,h]
            exact sub_left_inj.mp e
          · intro i j
            exact integralBoxSpan_le U _ (W.sub_mem (y i).property (y j).property)
          · intro i j k v
            have h := diam i.val j.val k v
            rw [← eqK, map_mul, show v (2:K) = 2 by simpa using v.map_natCast 2, pow_succ] at h
            linarith
      calc
        Fintype.card I = ∑ q : L ⧸ N, Fintype.card {i // key i = q} := by
          simpa only [Fintype.card_sigma] using (Fintype.card_congr (Equiv.sigmaFiberEquiv key)).symm
        _ ≤ ∑ _q : L ⧸ N, dyadicProduct U s := Finset.sum_le_sum fun q _ ↦ fibre q
        _ ≤ _ := by
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,show dyadicProduct U (s+1) = dyadicProduct U s * 2^(d*Module.finrank K W) from Finset.prod_range_succ ..,mul_comm]
          exact Nat.mul_le_mul_left _ (by simpa only [Nat.card_eq_fintype_card,Nat.cast_id] using rankBound)

/-- The number of active dyadic levels in each independent direction is
bounded by the ratio of the starting width to that successive minimum. -/
private theorem dyadicProduct_le (U : Submodule K (Vec K n)) (s : ℕ) :
    let d := Module.finrank ℚ K
    let q := (2:ℝ)^d
    (dyadicProduct U s : ℝ) ≤ ∏ i : Fin (Module.finrank K U),
      q*max 1 (q^s/relMinimum U (i.val+1)) := by
  classical
  intro d q
  let r := Module.finrank K U
  let rank (j : ℕ) := Module.finrank K (integralBoxSpan U (((2:ℝ)^(j+1))^d))
  have hr (j) : rank j ≤ r := Submodule.finrank_mono (integralBoxSpan_le ..)
  have qone : 1 ≤ q := one_le_pow₀ (by norm_num)
  have row (j) : (2:ℝ)^(d*rank j) = ∏ i ∈ Finset.range r, if i < rank j then q else 1 := by
    rw [pow_mul, ← Finset.prod_filter]
    have f : (Finset.range r).filter (fun i ↦ i < rank j) = Finset.range (rank j) := by
      ext i; simp only [Finset.mem_filter,Finset.mem_range]; have := hr j; omega
    rw [f,Finset.prod_const,Finset.card_range]
  have levels (i : ℕ) (hi : i < r) :
      (∏ j ∈ Finset.range s, if i < rank j then q else 1) ≤ q*max 1 (q^s/relMinimum U (i+1)) := by
    rw [← Finset.prod_filter,Finset.prod_const]
    let S := (Finset.range s).filter (fun j ↦ i < rank j)
    change q^S.card ≤ _
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h]; simp only [Finset.card_empty,pow_zero]
      exact one_le_mul_of_one_le_of_one_le qone (le_max_left ..)
    let l := S.min' h
    have mem := Finset.mem_filter.mp (S.min'_mem h)
    have ls : l < s := Finset.mem_range.mp mem.1
    have hl : relMinimum U (i+1) ≤ q^(l+1) := by
      rw [show q^(l+1) = ((2:ℝ)^(l+1))^d from pow_right_comm ..]
      exact relMinimum_le_of_rank U (by positivity) mem.2
    have μ : 0 < relMinimum U (i+1) := zero_lt_one.trans_le (relMinimum_one_le U (by omega) hi)
    have hc : S.card ≤ s-l := by
      rw [← Nat.card_Ico]
      apply Finset.card_le_card
      exact fun j hj ↦ Finset.mem_Ico.mpr ⟨S.min'_le _ hj, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩
    calc
      _ ≤ q * (q^s/relMinimum U (i+1)) := by
        rw [← mul_div_assoc]
        apply (le_div_iff₀ μ).mpr
        calc
          _ ≤ q^S.card*q^(l+1) := mul_le_mul_of_nonneg_left hl (by positivity)
          _ ≤ _ := by
            rw [← pow_add,← pow_succ']
            exact pow_le_pow_right₀ qone (by omega)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right ..) (zero_le_one.trans qone)
  calc
    _ = ∏ j ∈ Finset.range s, ∏ i ∈ Finset.range r, if i < rank j then q else 1 := by
      simp only [dyadicProduct,Nat.cast_prod,Nat.cast_pow,Nat.cast_ofNat]
      exact Finset.prod_congr rfl fun j _ ↦ row j
    _ = _ := Finset.prod_comm
    _ ≤ ∏ i ∈ Finset.range r, q*max 1 (q^s/relMinimum U (i+1)) := by
      apply Finset.prod_le_prod₀
      · intro i _; apply Finset.prod_nonneg; intro j _; split <;> positivity
      · exact fun i hi ↦ levels i (Finset.mem_range.mp hi)
    _ = _ := (Fin.prod_univ_eq_prod_range (fun i ↦ q*max 1 (q^s/relMinimum U (i+1))) r).symm

/-- The translated-fibre packing assertion in LATT, with a constant
depending only on the ambient dimension and the degree of the base field. -/
theorem translatedBox_minima (U : Submodule K (Vec K n)) (x : Vec K n) (B : ℝ) (hB : 1 ≤ B) :
    CardBound (translateSet U x ∩ integralBox K n B)
      ((((8:ℝ)^Module.finrank ℚ K)^n) * ∏ i : Fin (Module.finrank K U), max 1 (B/relMinimum U (i.val+1))) := by
  classical
  let D := translateSet U x ∩ integralBox K n B
  have finite : D.Finite := by
    have h := (integralWidth_card K B hB).1
    apply (Fintype.piFinset fun _ : Fin n ↦ h.toFinset).finite_toSet.subset
    exact fun z hz ↦ Fintype.mem_piFinset.mpr fun i ↦ h.mem_toFinset.mpr ⟨hz.2.1 i,hz.2.2 i⟩
  let := finite.fintype
  let d := Module.finrank ℚ K
  let R := B^((d:ℝ)⁻¹)
  have R₁ : 1 ≤ R := Real.one_le_rpow hB (by positivity)
  have Bpos : 0 < B := zero_lt_one.trans_le hB
  have powR : R^d = B := Real.rpow_inv_natCast_pow Bpos.le Module.finrank_pos.ne'
  obtain ⟨j,lo,hi⟩ := exists_nat_pow_near (by linarith : 1 ≤ 2*R) (by norm_num : (1:ℝ) < 2)
  let z (p : D) (i : Fin n) : 𝓞 K := ⟨p.val i,p.property.2.1 i⟩
  have size (p : D) (i) (v : InfinitePlace K) : v (z p i : K) ≤ R :=
    le_of_pow_le_pow_left₀ Module.finrank_pos.ne' (zero_le_one.trans R₁) (powR ▸ p.property.2.2 i v)
  have bound := dyadicPacking U (j+1) z
    (fun p q h ↦ Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i)))
    (fun p q ↦ by
      have h := U.sub_mem p.property.1 q.property.1
      change (p.val-x)-(q.val-x) ∈ U at h
      change p.val-q.val ∈ U
      simpa only [sub_sub_sub_cancel_right] using h)
    (fun p q i v ↦ ((v.val.sub_le_add _ _).trans (add_le_add (size p i v) (size q i v))).trans_lt
      (by linarith))
  have scale : ((2:ℝ)^d)^(j+1) ≤ 4^d*B := by
    rw [pow_right_comm,← powR,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by rw [pow_succ]; linarith) _
  refine ⟨finite,?_⟩
  calc
    (D.ncard : ℝ) = Fintype.card D := by rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    _ ≤ _ := (Nat.cast_le.mpr bound).trans (dyadicProduct_le U (j+1))
    _ ≤ ∏ i : Fin (Module.finrank K U), ((8:ℝ)^d * max 1 (B/relMinimum U (i.val+1))) := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (by positivity) (zero_le_one.trans (le_max_left ..)))
      intro i _
      have positive : 0 < relMinimum U (i.val+1) :=
        zero_lt_one.trans_le (relMinimum_one_le U (by omega) i.isLt)
      have four : 1 ≤ (4:ℝ)^d := one_le_pow₀ (by norm_num)
      calc
        _ ≤ (2:ℝ)^d * (4^d * max 1 (B/relMinimum U (i.val+1))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply max_le
          · exact one_le_mul_of_one_le_of_one_le four (le_max_left ..)
          · exact (div_le_div_of_nonneg_right scale positive.le).trans
              (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (le_max_right ..) (zero_le_one.trans four))
        _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      have rank : Module.finrank K U ≤ n := (Submodule.finrank_le U).trans_eq (Module.finrank_fin_fun K)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) rank)
        (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_left ..))

end DimensionGrowth
