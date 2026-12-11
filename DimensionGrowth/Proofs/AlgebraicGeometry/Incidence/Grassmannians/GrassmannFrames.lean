/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.UnequalGrid
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima

/-! Counting frames over the integers of a fixed number field.
The geometric condition is imposed after extending the original entries
to the algebraic closure; all frame counts use the original relative boxes. -/

@[expose] public noncomputable section
open Module NumberField
open scoped BigOperators

namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K]

/-- The entries of a frame, with each normal or basis vector in its own row. -/
def geometricFrame {r n : ℕ} (z : Fin r → Vec K n) : Vec (Alg K) (r * n) :=
  fun j ↦ let p := finProdFinEquiv.symm j; algebraMap K (Alg K) (z p.1 p.2)

omit [NumberField K] in
private theorem geometricFrame_injective {r n : ℕ} :
    Function.Injective (geometricFrame (K := K) (r := r) (n := n)) := by
  intro x y eq
  funext i j
  apply (algebraMap K (Alg K)).injective
  simpa only [geometricFrame, Equiv.symm_apply_apply] using congrFun eq (finProdFinEquiv (i, j))

/-- Frames in relative row widths Lᵢ, subject to a geometric condition
of codimension at least c, have count O((∏ Lᵢ)^n / J^c) for J ≤ min Lᵢ. -/
theorem integralFrameGrid (K : Type) [Field K] [NumberField K] (b r n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (S : Set (Vec (Alg K) (r * n))) (c : ℕ) (J : ℝ) (L : Fin r → ℝ),
      c ≤ r * n → 1 ≤ J → (∀ i, J ≤ L i) → complexity S b → dimAtMost S (r * n - c) →
      CardBound {z : Fin r → Vec K n | geometricFrame z ∈ S ∧ ∀ i, z i ∈ integralBox K n (L i)}
        (C * (∏ i, L i) ^ n / J ^ c) := by
  classical
  obtain ⟨C, hC, grid⟩ := constructibleGrid_minSide b (r * n)
  let q := (3 : ℝ) ^ finrank ℚ K
  have hq : 1 ≤ q := one_le_pow₀ (by norm_num)
  refine ⟨C * (q ^ r) ^ n, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (one_le_pow₀ hq)), ?_⟩
  intro S c J L hc hJ hL hb he
  let φ := algebraMap K (Alg K)
  have scalars (i : Fin r) := integralWidth_card K (L i) (hJ.trans (hL i))
  let G (i : Fin r) := ((scalars i).1.toFinset).image φ
  let row (j : Fin (r * n)) := (finProdFinEquiv.symm j : Fin r × Fin n).1
  have sizes (j) : ((G (row j)).card : ℝ) ≤ q * L (row j) := by
    have h := Finset.card_image_le (f := φ) (s := (scalars (row j)).1.toFinset)
    exact (Nat.cast_le.mpr h).trans (by simpa only [← Set.ncard_eq_toFinset_card] using (scalars (row j)).2)
  have full := grid (Alg K) S (G ∘ row) (r * n - c) c J (fun j ↦ q * L (row j))
    (by omega) hJ hb (by simpa only [Nat.cast_sub hc, Nat.cast_mul] using he)
    sizes (fun j ↦ (hL _).trans (le_mul_of_one_le_left
      (zero_le_one.trans (hJ.trans (hL _))) hq))
  let T := {z : Fin r → Vec K n | geometricFrame z ∈ S ∧ ∀ i, z i ∈ integralBox K n (L i)}
  have maps : T.MapsTo geometricFrame (S ∩ gridSet (G ∘ row)) := by
    intro z hz
    refine ⟨hz.1, fun j ↦ ?_⟩
    let p : Fin r × Fin n := finProdFinEquiv.symm j
    exact Finset.mem_image.mpr ⟨z p.1 p.2, (scalars p.1).1.mem_toFinset.mpr
      ⟨(hz.2 p.1).1 p.2, (hz.2 p.1).2 p.2⟩, rfl⟩
  have prod : (∏ j, q * L (row j)) = (q ^ r) ^ n * (∏ i, L i) ^ n := by
    rw [← Equiv.prod_comp (finProdFinEquiv : Fin r × Fin n ≃ _) (fun j ↦ q * L (row j))]
    simp only [row, Equiv.symm_apply_apply, Fintype.prod_prod_type, Fin.prod_const,
      ← Finset.prod_pow, Finset.prod_mul_distrib]
    rw [← pow_mul, ← pow_mul q r, Nat.mul_comm n r]
  refine ⟨(full.1.preimage geometricFrame_injective.injOn).subset maps, ?_⟩
  have le := (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn geometricFrame maps
    geometricFrame_injective.injOn full.1)).trans full.2
  rwa [prod, ← mul_assoc] at le

theorem integralScalars_lower (K : Type) [Field K] [NumberField K] :
    ∃ q ≥ (1 : ℝ), ∀ B ≥ (1 : ℝ), ∃ T : Finset K, B ≤ T.card ∧
      ∀ t ∈ T, integralWidth t (q * B) := by
  classical
  let b := (Module.finBasis ℤ (𝓞 K)).reindex (finCongr (RingOfIntegers.rank K))
  obtain ⟨q, hq, grid⟩ := idealBox_shifts b
  refine ⟨q, hq, ?_⟩
  intro B hB
  obtain ⟨G, h0, size, width⟩ := grid 1 ⊤ top_ne_bot B hB
  let f (x : Vec (𝓞 K) 1) : K := x 0
  have inj : Function.Injective f := fun x y eq ↦ funext fun i ↦ by
    rw [Subsingleton.elim i 0]
    exact Subtype.ext eq
  refine ⟨G.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj]
    simpa using size
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    simpa [f] using (width x hx 0 h0 0).2

theorem integralWidth_add_same {x y : K} {B : ℝ} (hB : 0 ≤ B)
    (hx : integralWidth x B) (hy : integralWidth y B) :
    integralWidth (x + y) (2 ^ finrank ℚ K * B) := by
  refine ⟨hx.1.add hy.1, fun v ↦ ?_⟩
  let R := B ^ ((finrank ℚ K : ℝ)⁻¹)
  have hR : 0 ≤ R := Real.rpow_nonneg hB _
  have powR : R ^ finrank ℚ K = B := Real.rpow_inv_natCast_pow hB finrank_pos.ne'
  have le : v (x + y) ≤ 2 * R := (v.val.add_le ..).trans (by
    rw [two_mul]
    exact add_le_add (le_of_pow_le_pow_left₀ finrank_pos.ne' hR ((hx.2 v).trans_eq powR.symm))
      (le_of_pow_le_pow_left₀ finrank_pos.ne' hR ((hy.2 v).trans_eq powR.symm)))
  exact (pow_le_pow_left₀ (apply_nonneg ..) le _).trans_eq (by rw [mul_pow, powR])

/-- Each later column changes by an integral multiple of the first. -/
def integralFirstColumnShear {r n : ℕ} (z w : Fin (r+1) → Vec K n) : Prop :=
  ∃ t : Fin r → K, (∀ i, IsIntegral ℤ (t i)) ∧
    w = z + (fun i ↦ (Fin.cons 0 t : Fin (r+1) → K) i • z 0)

/-- Shearing each of the other rows by an integral multiple of the first
supplies at least ∏ Lᵢ / L₀^(r+1) different independent frames for the
same subspace, inside boxes enlarged by one field-dependent constant. -/
theorem integralShearMultiplicity (K : Type) [Field K] [NumberField K] :
    ∃ A ≥ (1 : ℝ), ∀ (r n : ℕ) (z : Fin (r + 1) → Vec K n) (L : Fin (r + 1) → ℝ),
      1 ≤ L 0 → (∀ i, L 0 ≤ L i) → LinearIndependent K z →
      (∀ i, z i ∈ integralBox K n (L i)) →
      ∃ F : Finset (Fin (r + 1) → Vec K n), (∏ i, L i) / L 0 ^ (r + 1) ≤ F.card ∧
        ∀ w ∈ F, integralFirstColumnShear z w ∧ LinearIndependent K w ∧
          Submodule.span K (Set.range w) = Submodule.span K (Set.range z) ∧
          ∀ i, w i ∈ integralBox K n (A * L i) := by
  classical
  obtain ⟨q, hq, scalars⟩ := integralScalars_lower K
  let A := (2 : ℝ) ^ finrank ℚ K * q
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hq
  refine ⟨A, hA, ?_⟩
  intro r n z L h0 small hi box
  have pos := zero_lt_one.trans_le h0
  have nonneg (i) := zero_le_one.trans (h0.trans (small i))
  choose T size width using fun i : Fin r ↦
    scalars (L i.succ / L 0) ((one_le_div pos).mpr (small _))
  let shear (t : Fin r → K) := z + (fun i ↦ (Fin.cons 0 t : Fin (r + 1) → K) i • z 0)
  have independent (t) : LinearIndependent K (shear t) :=
    (linearIndependent_add_smul_iff (c := Fin.cons 0 t) (i := 0) (by simp)).mpr hi
  have inj : Function.Injective shear := by
    intro t u eq
    funext i
    apply smul_left_injective K (hi.ne_zero 0)
    simpa [shear] using congrFun eq i.succ
  refine ⟨(Fintype.piFinset T).image shear, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, Fintype.card_piFinset, Nat.cast_prod]
    calc
      _ = ∏ i : Fin r, L i.succ / L 0 := by
        rw [Fin.prod_univ_succ L, Finset.prod_div_distrib, Fin.prod_const, pow_succ]
        field_simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg (nonneg _) pos.le) (fun i _ ↦ size i)
  · intro w hw
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
    let U := Submodule.span K (Set.range z)
    have mem (i) : z i ∈ U := Submodule.subset_span (Set.mem_range_self i)
    refine ⟨⟨t, fun i ↦ (width i (t i) (Fintype.mem_piFinset.mp ht i)).1, rfl⟩,
      independent t, Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact U.add_mem (mem i) (U.smul_mem _ (mem 0))
    · rw [finrank_span_eq_card hi, finrank_span_eq_card (independent t)]
    · intro i
      cases i using Fin.cases with
      | zero =>
        simpa only [shear, Pi.add_apply, Fin.cons_zero, zero_smul, add_zero] using
          (show z 0 ∈ integralBox K n (A * L 0) from ⟨(box 0).1, fun j v ↦ ((box 0).2 j v).trans
            (le_mul_of_one_le_left pos.le hA)⟩)
      | succ i =>
        have ht' := width i (t i) (Fintype.mem_piFinset.mp ht i)
        have hprod (j) : integralWidth (t i * z 0 j) (q * L i.succ) := by
          refine ⟨ht'.1.mul ((box 0).1 j), fun v ↦ ?_⟩
          rw [map_mul, mul_pow]
          exact (mul_le_mul (ht'.2 v) ((box 0).2 j v) (pow_nonneg (apply_nonneg ..) _)
            (mul_nonneg (zero_le_one.trans hq) (div_nonneg (nonneg _) pos.le))).trans_eq
              (by rw [mul_assoc, div_mul_cancel₀ _ pos.ne'])
        have add (j) := integralWidth_add_same (x := z i.succ j)
          (mul_nonneg (zero_le_one.trans hq) (nonneg i.succ))
          ⟨(box i.succ).1 j, fun v ↦ ((box i.succ).2 j v).trans (le_mul_of_one_le_left (nonneg _) hq)⟩
          (hprod j)
        exact ⟨fun j ↦ (add j).1, fun j v ↦ ((add j).2 v).trans_eq (mul_assoc ..).symm⟩

/-- The frame count retaining only independence, span and widths. -/
theorem integralFrameMultiplicity (K : Type) [Field K] [NumberField K] :
    ∃ A ≥ (1 : ℝ), ∀ (r n : ℕ) (z : Fin (r+1) → Vec K n) (L : Fin (r+1) → ℝ),
      1 ≤ L 0 → (∀ i, L 0 ≤ L i) → LinearIndependent K z →
      (∀ i, z i ∈ integralBox K n (L i)) →
      ∃ F : Finset (Fin (r+1) → Vec K n), (∏ i, L i)/L 0^(r+1) ≤ F.card ∧
        ∀ w ∈ F, LinearIndependent K w ∧ Submodule.span K (Set.range w) = Submodule.span K (Set.range z) ∧
          ∀ i, w i ∈ integralBox K n (A*L i) := by
  obtain ⟨A, hA, mult⟩ := integralShearMultiplicity K
  refine ⟨A, hA, fun r n z L hL order ind box ↦ ?_⟩
  obtain ⟨F, size, data⟩ := mult r n z L hL order ind box
  exact ⟨F, size, fun w hw ↦ (data w hw).2⟩

/-- Count K-subspaces by full frames in prescribed row widths. For a
family of rank r+1 spaces in K^(n+1), the geometric input is an ambient
frame locus of codimension c containing *all* bases of its members.
With P = ∏ Lᵢ and J = L₀ the count is O(P^n J^(r+1) / J^c). -/
theorem grassmannFrame_count (K : Type) [Field K] [NumberField K] (b r n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (T : Set (Submodule K (Vec K (n + 1))))
      (S : Set (Vec (Alg K) ((r + 1) * (n + 1)))) (c : ℕ) (L : Fin (r + 1) → ℝ),
      c ≤ (r + 1) * (n + 1) → 1 ≤ L 0 → (∀ i, L 0 ≤ L i) →
      complexity S b → dimAtMost S (((r + 1) * (n + 1) - c : ℕ) : ℤ) →
      (∀ U ∈ T, ∃ z : Fin (r + 1) → Vec K (n + 1), LinearIndependent K z ∧
        Submodule.span K (Set.range z) = U ∧ ∀ i, z i ∈ integralBox K (n + 1) (L i)) →
      (∀ z : Fin (r + 1) → Vec K (n + 1), LinearIndependent K z →
        Submodule.span K (Set.range z) ∈ T → geometricFrame z ∈ S) →
      CardBound T (C * (∏ i, L i) ^ n * L 0 ^ (r + 1) / L 0 ^ c) := by
  classical
  obtain ⟨A, hA, lower⟩ := integralFrameMultiplicity K
  obtain ⟨B, hB, upper⟩ := integralFrameGrid K b (r + 1) (n + 1)
  let C := B * (A ^ (r + 1)) ^ (n + 1)
  refine ⟨C, one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (one_le_pow₀ hA)), ?_⟩
  intro T S c L hc hJ small hb he covers closed
  let J := L 0
  let P := ∏ i, L i
  have pos : 0 < J := zero_lt_one.trans_le hJ
  have ppos : 0 < P := Finset.prod_pos fun i _ ↦ pos.trans_le (small i)
  let spanOf (z : Fin (r + 1) → Vec K (n + 1)) := Submodule.span K (Set.range z)
  let M := {z : Fin (r + 1) → Vec K (n + 1) | geometricFrame z ∈ S ∧
    ∀ i, z i ∈ integralBox K (n + 1) (A * L i)}
  have enlarged (i) : L i ≤ A * L i := le_mul_of_one_le_left (pos.le.trans (small i)) hA
  have hM : CardBound M (C * P ^ (n + 1) / J ^ c) := by
    have h := upper S c J (fun i ↦ A * L i) hc hJ
      (fun i ↦ (small i).trans (enlarged i)) hb
      (by simpa only [Nat.cast_sub hc, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using he)
    simpa only [Finset.prod_mul_distrib, Fin.prod_const, mul_pow, C, P, mul_assoc] using h
  have subset : T ⊆ spanOf '' M := by
    intro U hU
    obtain ⟨z, li, hz, box⟩ := covers U hU
    exact ⟨z, ⟨closed z li (hz ▸ hU), fun i ↦
      ⟨(box i).1, fun j v ↦ ((box i).2 j v).trans (enlarged i)⟩⟩, hz⟩
  have finite := (hM.1.image spanOf).subset subset
  let F := hM.1.toFinset
  have fibre (U) (hU : U ∈ finite.toFinset) :
      P / J ^ (r + 1) ≤ ((F.filter fun z ↦ spanOf z = U).card : ℝ) := by
    have mem := finite.mem_toFinset.mp hU
    obtain ⟨z, hi, hz, box⟩ := covers U mem
    obtain ⟨E, size, frames⟩ := lower r (n + 1) z L hJ small hi box
    apply size.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro w hw
    obtain ⟨ind, eq, widths⟩ := frames w hw
    have eq' : spanOf w = U := eq.trans hz
    exact Finset.mem_filter.mpr ⟨hM.1.mem_toFinset.mpr ⟨closed w ind ((eq.trans hz) ▸ mem), widths⟩, eq'⟩
  have total : (T.ncard : ℝ) * (P / J ^ (r + 1)) ≤ C * P ^ (n + 1) / J ^ c := calc
    _ = ∑ _U ∈ finite.toFinset, P / J ^ (r + 1) := by simp [← Set.ncard_eq_toFinset_card]
    _ ≤ ∑ U ∈ finite.toFinset, ((F.filter fun z ↦ spanOf z = U).card : ℝ) := Finset.sum_le_sum fibre
    _ ≤ (F.card : ℝ) := by
      exact_mod_cast ((Finset.sum_card_fiberwise_eq_card_filter F finite.toFinset spanOf).le.trans
        (Finset.card_filter_le ..))
    _ ≤ _ := by simpa only [F, ← Set.ncard_eq_toFinset_card] using hM.2
  refine ⟨finite, (le_div_iff₀ (pow_pos pos _)).mpr ?_⟩
  have cancel := (le_div_iff₀ (pow_pos pos _)).mp total
  apply (mul_le_mul_iff_left₀ ppos).mp
  calc
    _ = (T.ncard * (P / J ^ (r + 1)) * J ^ c) * J ^ (r + 1) := by field_simp
    _ ≤ (C * P ^ (n + 1)) * J ^ (r + 1) := mul_le_mul_of_nonneg_right cancel (pow_nonneg pos.le _)
    _ = _ := by rw [pow_succ]; ring

end DimensionGrowth
