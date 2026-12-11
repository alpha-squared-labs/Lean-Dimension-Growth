/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicSlices
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxCutoff
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.PoissonBudget

/-! The diagonal of the centered cubic indicator in the count using smooth cubic slices. -/

public noncomputable section

open MvPolynomial NumberField FourierTransform
open scoped BigOperators SchwartzMap

namespace DimensionGrowth

/-- Fourier transform of the centered zero-set indicator, including the
zero frequency. Centering removes exactly the trivial scalar character. -/
theorem centeredFT_of_phase_bounds {k : Type*} [Field k] [Fintype k] {n : ℕ}
    (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (F : Poly k n) (l : Vec k n) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ a : k, a ≠ 0 → ‖∑ x : Vec k n, ψ (a*eval x F + dot l x)‖ ≤ M) :
    ‖singleFT ψ (centered F Set.univ) l‖ ≤ M := by
  classical
  let A := (Finset.univ : Finset k).erase 0
  let q := Fintype.card k
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have horth (z : k) : ∑ a : k, ψ (a*z) = if z = 0 then (q : ℂ) else 0 := by
    simpa only [q, Nat.cast_ite, Nat.cast_zero] using AddChar.sum_mulShift z (AddChar.IsPrimitive.of_ne_one hψ)
  have hcent (x : Vec k n) :
      centered F Set.univ x = (∑ a ∈ A, ψ (a*eval x F)) / q := by
    apply (eq_div_iff hq).mpr
    have he := (Finset.univ.sum_erase_add (fun a : k ↦ ψ (a*eval x F)) (Finset.mem_univ 0)).trans (horth _)
    change (∑ a ∈ A, ψ (a*eval x F)) + ψ (0*eval x F) = _ at he
    simp only [zero_mul, AddChar.map_zero_eq_one] at he
    rw [eq_sub_of_add_eq he]
    by_cases hz : eval x F = 0 <;> simp [centered, hz, q, sub_mul]
  have heq : singleFT ψ (centered F Set.univ) l =
      (∑ a ∈ A, ∑ x : Vec k n, ψ (a*eval x F + dot l x)) / q := by
    simp only [singleFT, hcent, div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div,
      AddChar.map_add_eq_mul]
    rw [Finset.sum_comm]
  rw [heq, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hqr).mpr
  calc
    _ ≤ ∑ a ∈ A, ‖∑ x : Vec k n, ψ (a*eval x F + dot l x)‖ := norm_sum_le ..
    _ ≤ ∑ _a ∈ A, M := Finset.sum_le_sum (fun a ha ↦ hb a (Finset.mem_erase.mp ha).1)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ A)) hM

/-- Deligne's smooth-leading-form estimate gives a uniform bound also
after centering the indicator and adding an arbitrary linear frequency. -/
theorem smoothCubic_centeredFT (weil : Claim.smoothLeadingFormSum) {k : Type} [Field k] [Fintype k]
    {n : ℕ} (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (F : Poly k n) (hf : F.totalDegree = 3)
    (hc : Nat.Coprime 3 (ringChar k)) (hs : singularCone (atInfinity F) ⊆ {0}) (l : Vec k n) :
    ‖singleFT ψ (centered F Set.univ) l‖ ≤ (2:ℝ)^n*residueSize k^((n:ℝ)/2) := by
  classical
  apply centeredFT_of_phase_bounds ψ hψ F l _ (mul_nonneg (by positivity)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  intro a ha
  let v : Vec k n := a⁻¹ • l
  have hv : (linForm v).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun i _ ↦ (isHomogeneous_X k i).C_mul _)
  have hlt : (linForm v).totalDegree < 3 := hv.totalDegree_le.trans_lt (by decide)
  have hdeg : (F+linForm v).totalDegree = 3 :=
    (totalDegree_add_eq_left_of_totalDegree_lt (hf ▸ hlt)).trans hf
  have hinf : atInfinity (F+linForm v) = atInfinity F := by
    simp only [atInfinity, hdeg, hf, map_add, homogeneousComponent_eq_zero 3 _ hlt, add_zero]
  have hbound := weil k n (F+linForm v) (ψ.mulShift a) (AddChar.IsPrimitive.of_ne_one hψ ha)
    (by omega) (hdeg ▸ hc) (hinf ▸ hs)
  have hphase (x : Vec k n) :
      a * eval x (F+linForm v) = a*eval x F + dot l x := by
    have hlin : eval x (linForm v) = a⁻¹ * dot l x := by
      simp [linForm, dot, v, Finset.mul_sum, mul_assoc]
    rw [map_add, hlin, mul_add, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  simp only [hdeg, phaseSum, Set.mem_univ, ite_true, AddChar.mulShift_apply, hphase] at hbound
  norm_num [residueSize] at hbound
  exact hbound

/-- The actual physical product weight for one shift in integral coordinates. -/
def shiftProduct {K : Type} [Field K] {r n : ℕ} (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (w : 𝓢(ℝ, ℂ)) (t : ℝ) (ht : 0 < t) (h x : Vec (𝓞 K) n) : ℂ :=
  ∏ i, ∏ j, scaledCorrelationWeight w t ht (b.equivFun (h i) j) (b.equivFun (x i) j)

/-- Completion in the original number-field box costs a uniform constant
times the maximum of the unnormalized complete Fourier sums when N(Q) ≥ B.
Both sides refer to the same residue function. -/
theorem incompleteSum_of_completeFT {K : Type} [Field K] [NumberField K] (n : ℕ)
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)]
      (_hQ : Q ≠ ⊥) (B t : ℝ) (ht : 0 < t), 1 ≤ B → B ≤ (Q.absNorm : ℝ) →
      t^(Module.finrank ℚ K) = B →
      letI := Ideal.Quotient.field Q
      ∀ (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (g : Vec (𝓞 K ⧸ Q) n → ℂ) (M : ℝ) (h : Vec (𝓞 K) n),
        ψ ≠ 1 → 0 ≤ M → (∀ l, ‖singleFT ψ g l‖ ≤ M) →
        let term := fun x ↦ shiftProduct b w t ht h x * g (fun i ↦ Ideal.Quotient.mk Q (x i))
        Summable term ∧ ‖∑' x, term x‖ ≤ C*M := by
  classical
  obtain ⟨C, hC, hmass⟩ := fixedShiftFourierMass b w n
  refine ⟨C, hC, ?_⟩
  intro Q _ _ hQ B t ht hB hq htB
  let := Ideal.Quotient.field Q
  intro ψ g M h hψ hM hg term
  let f (i : Fin n) (j) := scaledCorrelationWeight w t ht (b.equivFun (h i) j)
  let P (y : Vec (dualIdeal Q) n) := ∏ i, ∏ j, 𝓕 (f i j) (basisTrace b (y i) j)
  let l (y : Vec (dualIdeal Q) n) := fun i ↦
    traceFrequency Q hQ ψ (AddChar.IsPrimitive.of_ne_one hψ) (y i) (y i).property
  let raw (y : Vec (dualIdeal Q) n) := P y * singleFT ψ g (l y)
  let coeff (y : Vec (dualIdeal Q) n) := ‖normalizedPoissonWeight b w Q 1 t ht h y‖
  obtain ⟨hs, hsum⟩ := numberFieldWeightPoisson b Q hQ ψ hψ f g
  change Summable (fun y ↦ ‖raw y‖) at hs
  change HasSum term ((∑' y, raw y)/(Q.absNorm:ℂ)^n) at hsum
  obtain ⟨hsC, hbC⟩ := hmass Q B t ht hQ hB hq htB h
  have hterm (y) : ‖raw y‖/(Q.absNorm:ℝ)^n ≤ coeff y*M := by
    change ‖P y * _‖/_ ≤ ‖normalizedPoissonWeight b w Q 1 t ht h y‖*_
    rw [normalizedPoissonWeight, Complex.ofReal_one, one_pow, one_mul, norm_div, norm_pow,
      Complex.norm_natCast, norm_mul, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (hg _) (div_nonneg (norm_nonneg _) (by positivity))
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq, norm_div, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ (∑' y, ‖raw y‖)/(Q.absNorm:ℝ)^n := div_le_div_of_nonneg_right (norm_tsum_le_tsum_norm hs) (by positivity)
    _ ≤ (∑' y, coeff y)*M := by
      rw [← tsum_div_const, ← tsum_mul_right]
      exact (hs.div_const _).tsum_le_tsum hterm (hsC.mul_right M)
    _ ≤ _ := mul_le_mul_of_nonneg_right hbC hM

/-- Real values of the centered indicator on the whole residue space. -/
def centeredReal {k : Type*} [Field k] [Fintype k] {m : ℕ} (F : Poly k m) (y : Vec k m) : ℝ := by
  classical exact (if eval y F = 0 then 1 else 0) - (Fintype.card k : ℝ)⁻¹

private theorem centeredReal_coe {k : Type*} [Field k] [Fintype k] {m : ℕ} (F : Poly k m) (y) :
    (centeredReal F y : ℂ) = centered F Set.univ y := by
  classical
  by_cases h : eval y F = 0 <;> simp [centeredReal, centered, h]

private theorem centeredReal_sq {k : Type*} [Field k] [Fintype k] {m : ℕ} (F : Poly k m) (y) :
    (centeredReal F y)^2 ≤ centeredReal F y + 2/(Fintype.card k : ℝ) := by
  classical
  have hq : (1:ℝ) ≤ Fintype.card k := by exact_mod_cast Fintype.card_pos (α := k)
  have hle := inv_le_one_of_one_le₀ hq
  have hn : 0 ≤ (Fintype.card k : ℝ)⁻¹ := by positivity
  have hsq := mul_nonneg hn (sub_nonneg.mpr hle)
  by_cases h : eval y F = 0 <;> simp only [centeredReal, h, ite_true, ite_false, zero_sub, div_eq_mul_inv]
    <;> nlinarith only [hsq, hn]

/-- The real integral-basis cutoff used in both the finite difference
and its diagonal. -/
def cutoffProduct {K : Type} [Field K] {r m : ℕ} (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (u : ℝ → ℝ) (t : ℝ) (x : Vec (𝓞 K) m) : ℝ :=
  ∏ i, ∏ j, u ((b.equivFun (x i) j : ℝ)/t)

private theorem cutoffProduct_unit {K : Type} [Field K] {r m : ℕ}
    (b : Module.Basis (Fin r) ℤ (𝓞 K)) {u : ℝ → ℝ} (hu : ∀ z, 0 ≤ u z ∧ u z ≤ 1) (t : ℝ)
    (x : Vec (𝓞 K) m) : 0 ≤ cutoffProduct b u t x ∧ cutoffProduct b u t x ≤ 1 :=
  ⟨Finset.prod_nonneg (fun _ _ ↦ Finset.prod_nonneg (fun _ _ ↦ (hu _).1)),
    Finset.prod_le_one₀ (fun _ _ ↦ Finset.prod_nonneg (fun _ _ ↦ (hu _).1))
      (fun _ _ ↦ Finset.prod_le_one₀ (fun _ _ ↦ (hu _).1) (fun _ _ ↦ (hu _).2))⟩

private theorem shiftProduct_zero {K : Type} [Field K] {r m : ℕ}
    (b : Module.Basis (Fin r) ℤ (𝓞 K)) (u : ℝ → ℝ) (w : 𝓢(ℝ, ℂ)) (hw : ∀ z, w z = (u z:ℂ))
    (t : ℝ) (ht : 0 < t) (x : Vec (𝓞 K) m) :
    shiftProduct b w t ht 0 x = ((cutoffProduct b u t x)^2 : ℝ) := by
  simp [shiftProduct, cutoffProduct, scaledCorrelationWeight_apply, hw, div_eq_inv_mul, ← sq,
    Complex.ofReal_prod, Finset.prod_pow, smul_eq_mul]

/-- The ambient integral grid of a fixed enlargement of the relative box. -/
private theorem cutoffGrid {K : Type} [Field K] [NumberField K] (n : ℕ) {B M : ℝ} (hB : 1 ≤ B)
    (hM : 1 ≤ M) : ∃ J : Finset (Vec (𝓞 K) n),
    (∀ x, x ∈ J ↔ ∀ i, integralWidth (x i : K) (M*B)) ∧
    (J.card : ℝ) ≤ (3^(Module.finrank ℚ K)*M)^n * B^n := by
  classical
  have hMB := one_le_mul_of_one_le_of_one_le hM hB
  have h : CardBound {z : 𝓞 K | integralWidth (z:K) (M*B)}
      (3^(Module.finrank ℚ K)*(M*B)) := by
    simpa [max_eq_right hMB] using idealCosetWidth_card (⊤ : Ideal (𝓞 K)) top_ne_bot 0 _ (zero_le_one.trans hMB)
  refine ⟨Fintype.piFinset (fun _ : Fin n ↦ h.1.toFinset), fun x ↦ ?_, ?_⟩
  · simp only [Fintype.mem_piFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  · rw [Fintype.card_piFinset_const, Nat.cast_pow, ← Set.ncard_eq_toFinset_card _ h.1]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h.2 n).trans_eq (by rw [← mul_assoc, mul_pow])

/-- An upper bound for all complete Fourier coefficients of the centered
indicator controls its weighted second moment on the original lattice. -/
theorem centeredDiagonal_of_transform {K : Type} [Field K] [NumberField K]
    (m : ℕ) (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ → ℝ) (w : 𝓢(ℝ, ℂ))
    (hw : ∀ z, w z = (u z:ℂ) ∧ 0 ≤ u z ∧ u z ≤ 1) (M : ℝ) (hM : 1 ≤ M) (a : ℝ) (ha : 0≤a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)]
      (_hQ : Q ≠ ⊥) (B t : ℝ) (_ht : 0 < t), 1 ≤ B → B ≤ (Q.absNorm:ℝ) →
      t^(Module.finrank ℚ K) = B →
      letI := Ideal.Quotient.field Q
      ∀ (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (F : Poly (𝓞 K ⧸ Q) m),
        ∀ Y : ℝ, ψ ≠ 1 → 0≤Y → (∀ l, ‖singleFT ψ (centered F Set.univ) l‖ ≤ a*Y) →
        let W := fun x : Vec (𝓞 K) m ↦ cutoffProduct b u t x
        (∀ x, W x ≠ 0 → ∀ i, integralWidth (x i : K) (M*B)) →
        ∀ E : Finset (Vec (𝓞 K) m),
          ∑ x ∈ E, (W x * centeredReal F (fun i ↦ Ideal.Quotient.mk Q (x i)))^2 ≤
            C*(B^m/(Q.absNorm:ℝ) + Y) := by
  classical
  obtain ⟨H, hH, complete⟩ := incompleteSum_of_completeFT m b w
  let D := (3^(Module.finrank ℚ K)*M)^m
  let A := H*a
  have hD : 0 ≤ D := pow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hM)) _
  have hA : 0 ≤ A := mul_nonneg hH ha
  refine ⟨max (2*D) A, (le_max_right ..).trans' hA, ?_⟩
  intro Q _ _ hQ B t ht hB hq htB
  let := Ideal.Quotient.field Q
  intro ψ F Y hψ hY hfbound W houter E
  let q := (Q.absNorm:ℝ)
  have hqpos : 0 < q := zero_lt_one.trans_le (hB.trans hq)
  have hcard : Fintype.card (𝓞 K ⧸ Q) = Q.absNorm := by
    rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
  let g (x : Vec (𝓞 K) m) := centeredReal F (fun i ↦ Ideal.Quotient.mk Q (x i))
  have hcompl := (complete Q hQ B t ht hB hq htB ψ (centered F Set.univ) (a*Y) 0
    hψ (mul_nonneg ha hY) hfbound).2
  obtain ⟨J, hJ, hJN⟩ := cutoffGrid (K := K) m hB hM
  have hout (x) (hx : x ∉ J) : W x = 0 := by
    by_contra hn
    exact hx ((hJ x).mpr (houter x hn))
  let mass (x : Vec (𝓞 K) m) := (W x)^2
  have hm (x) : 0 ≤ mass x := sq_nonneg _
  have hm1 (x) : mass x ≤ 1 := by
    obtain ⟨hx,hy⟩ := cutoffProduct_unit b (fun z ↦ (hw z).2) t x
    exact pow_le_one₀ hx hy
  have same (x) : shiftProduct b w t ht 0 x * centered F Set.univ (fun i ↦ Ideal.Quotient.mk Q (x i)) =
      ((mass x*g x : ℝ):ℂ) := by
    rw [shiftProduct_zero b u w (fun z ↦ (hw z).1), ← centeredReal_coe, Complex.ofReal_mul]
  rw [show (∑' x, shiftProduct b w t ht 0 x * centered F Set.univ
      (fun i ↦ Ideal.Quotient.mk Q (x i))) = (∑ x ∈ J, mass x*g x : ℝ) by
    simp_rw [same]
    rw [tsum_eq_sum (s := J), Complex.ofReal_sum]
    exact fun x hx ↦ by simp [mass, hout x hx],
    Complex.norm_real, Real.norm_eq_abs, ← mul_assoc] at hcompl
  have hsigned : (∑ x ∈ J, mass x*g x) ≤ A*Y := (le_abs_self _).trans hcompl
  have hmass : (∑ x ∈ J, mass x) ≤ D*B^m :=
    ((Finset.sum_le_sum (s := J) (fun x _ ↦ hm1 x)).trans_eq (by simp)).trans hJN
  have hextend : (∑ x ∈ E, (W x*g x)^2) ≤ ∑ x ∈ J, (W x*g x)^2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (s := E) (t := E ∪ J)
      Finset.subset_union_left (fun _ _ _ ↦ sq_nonneg _)).trans_eq ?_
    exact (Finset.sum_subset Finset.subset_union_right (fun x _ hx ↦ by simp [hout x hx])).symm
  refine hextend.trans ?_
  calc
    (∑ x ∈ J, (W x*g x)^2) ≤ ∑ x ∈ J, (mass x*g x + 2/q*mass x) := by
      apply Finset.sum_le_sum
      intro x _
      have hv : (g x)^2 ≤ g x+2/q := by
        simpa only [g, hcard, q] using centeredReal_sq F (fun i ↦ Ideal.Quotient.mk Q (x i))
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hv (hm x)).trans_eq (by ring)
    _ ≤ A*Y + 2/q*(D*B^m) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add hsigned (mul_le_mul_of_nonneg_left hmass (by positivity))
    _ ≤ _ := by
      rw [show 2/q*(D*B^m) = (2*D)*(B^m/q) by ring, add_comm, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_right ..) hY)

/-- On a smooth cubic slice the actual weighted diagonal is bounded by
C(B^m/N(Q) + N(Q)^(m/2)). This applies to every finite subset of the original
lattice, with one constant for all the reduced polynomials and all Q. -/
theorem smoothDiagonal_slice (weil : Claim.smoothLeadingFormSum) {K : Type} [Field K] [NumberField K]
    (m : ℕ) (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ → ℝ) (w : 𝓢(ℝ, ℂ))
    (hw : ∀ z, w z = (u z:ℂ) ∧ 0 ≤ u z ∧ u z ≤ 1) (M : ℝ) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)]
      (_hQ : Q ≠ ⊥) (B t : ℝ) (_ht : 0 < t), 1 ≤ B → B ≤ (Q.absNorm:ℝ) →
      t^(Module.finrank ℚ K) = B →
      letI := Ideal.Quotient.field Q
      ∀ (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (F : Poly (𝓞 K ⧸ Q) m),
        ψ ≠ 1 → F.totalDegree = 3 → Nat.Coprime 3 (ringChar (𝓞 K ⧸ Q)) →
        singularCone (atInfinity F) ⊆ {0} →
        let W := fun x : Vec (𝓞 K) m ↦ cutoffProduct b u t x
        (∀ x, W x ≠ 0 → ∀ i, integralWidth (x i : K) (M*B)) →
        ∀ E : Finset (Vec (𝓞 K) m),
          ∑ x ∈ E, (W x * centeredReal F (fun i ↦ Ideal.Quotient.mk Q (x i)))^2 ≤
            C*(B^m/(Q.absNorm:ℝ) + (Q.absNorm:ℝ)^((m:ℝ)/2)) := by
  obtain ⟨C,pos,diagonal⟩ := centeredDiagonal_of_transform m b u w hw M hM ((2:ℝ)^m) (by positivity)
  refine ⟨C,pos,?_⟩
  intro Q _ _ hQ B t ht hB room vol
  let _ := Ideal.Quotient.field Q
  intro ψ F nt deg prime smooth
  have card : Fintype.card (𝓞 K ⧸ Q)=Q.absNorm := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  apply diagonal Q hQ B t ht hB room vol ψ F _ nt (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  intro l
  simpa only [residueSize,card] using smoothCubic_centeredFT weil ψ nt F deg prime smooth l

/-- A complete-transform error of order q^s is absorbed into B^m/q
whenever (1+θ)(s+1) ≤ m. -/
theorem diagonalTransform_scale {B q θ s : ℝ} {m : ℕ} (hB : 1 ≤ B) (hq : 0 < q)
    (hhi : q ≤ 2*B^(1+θ)) (sp : 0≤s) (he : (1+θ)*(s+1) ≤ m) :
    q^s ≤ (2:ℝ)^(s+1) * (B^m/q) := by
  have hB₀ := zero_lt_one.trans_le hB
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hq).mpr
  rw [← Real.rpow_add_one hq.ne']
  calc
    _ ≤ (2*B^(1+θ))^(s+1) := Real.rpow_le_rpow hq.le hhi (by positivity)
    _ = (2:ℝ)^(s+1) * B^((1+θ)*(s+1)) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hB₀.le _), ← Real.rpow_mul hB₀.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hB he).trans_eq
      (Real.rpow_natCast ..)) (by positivity)

/-- In the dyadic range Q ≤ 2 B^(1+θ), the smooth-block error Q^(m/2)
is absorbed by B^m/Q under the precise exponent condition. -/
theorem smoothDiagonal_scale {B q θ : ℝ} {m : ℕ} (hB : 1 ≤ B) (hq : 0 < q)
    (hhi : q ≤ 2*B^(1+θ)) (he : (1+θ)*((m:ℝ)/2+1) ≤ m) :
    q^((m:ℝ)/2) ≤ (2:ℝ)^((m:ℝ)/2+1) * (B^m/q) :=
  diagonalTransform_scale hB hq hhi (by positivity) he

private theorem cutoffProduct_append {K : Type} [Field K] {r m s : ℕ} (b : Module.Basis (Fin r) ℤ (𝓞 K))
    (u : ℝ → ℝ) (t : ℝ) (x : Vec (𝓞 K) m) (z : Vec (𝓞 K) s) :
    cutoffProduct b u t (Fin.append x z) = cutoffProduct b u t x * cutoffProduct b u t z := by
  simp [cutoffProduct, Fin.prod_univ_add]

/-- The diagonal for the count using smooth cubic slices on the full integral lattice. The same fixed cutoff
works on every coordinate block. In the m smooth directions its cost is B^m/Q,
and the s complementary coordinates cost B^s. The reduced leading block and
the nontrivial character may vary with Q. -/
theorem smoothBlockDiagonal (weil : Claim.smoothLeadingFormSum) {K : Type} [Field K] [NumberField K]
    (m s : ℕ) (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) :
    ∃ (u : ℝ → ℝ) (w : 𝓢(ℝ, ℂ)) (M C : ℝ), HasCompactSupport u ∧ 1 ≤ M ∧ 0 ≤ C ∧
      (∀ z, w z = (u z:ℂ) ∧ 0 ≤ u z ∧ u z ≤ 1) ∧
      (∀ (n : ℕ) (t : ℝ), 0 < t → ∀ x : Vec (𝓞 K) n,
        ((∀ i, integralWidth (x i : K) (t^(Module.finrank ℚ K))) → cutoffProduct b u t x = 1) ∧
        (cutoffProduct b u t x ≠ 0 → ∀ i, integralWidth (x i : K) (M*t^(Module.finrank ℚ K)))) ∧
      ∀ (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)] (_hQ : Q ≠ ⊥) (B t θ : ℝ),
        0 < t → 1 ≤ B → t^(Module.finrank ℚ K) = B → B ≤ (Q.absNorm : ℝ) →
        (Q.absNorm : ℝ) ≤ 2*B^(1+θ) → (1+θ)*((m:ℝ)/2+1) ≤ m →
        letI := Ideal.Quotient.field Q
        ∀ (F : Poly (𝓞 K ⧸ Q) (m+s)) (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ ≠ 1 →
          Nat.Coprime 3 (ringChar (𝓞 K ⧸ Q)) → F.IsHomogeneous 3 →
          let F₀ := freezeTrailing (0 : Vec (𝓞 K ⧸ Q) s) F
          F₀ ≠ 0 → singularCone (geometric F₀) ⊆ {0} →
          ∀ f : Vec (𝓞 K) (m+s) →₀ ℝ,
            (∀ x, f x = cutoffProduct b u t x * centeredReal F (fun i ↦ Ideal.Quotient.mk Q (x i))) →
            (∑ x ∈ f.support, (f x)^2) ≤ C*B^(m+s)/(Q.absNorm:ℝ) := by
  classical
  obtain ⟨u,w,M, hcs,hM,hw, hcut⟩ := integralBasisCutoff b
  obtain ⟨C, hC, slice⟩ := smoothDiagonal_slice weil m b u w hw M hM
  let D := (3^(Module.finrank ℚ K)*M)^s
  let A := (2:ℝ)^((m:ℝ)/2+1)
  have hD : 0 ≤ D := pow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hM)) _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨u,w,M,D*C*(1+A),hcs,hM,by positivity,hw,fun n t ht x ↦
    ⟨fun hx ↦ (hcut n t ht).2.1 x hx, fun hx ↦ (hcut n t ht).2.2 x hx⟩, ?_⟩
  intro Q _ _ hQ B t θ ht hB htB hlo hhi hexp
  let := Ideal.Quotient.field Q
  intro F ψ hψ hc hf F₀ h₀ hs f hfval
  let red := Ideal.Quotient.mk Q
  let q := (Q.absNorm:ℝ)
  have hq : 0 < q := zero_lt_one.trans_le (hB.trans hlo)
  let U (x : Vec (𝓞 K) (m+s)) := (cutoffProduct b u t x * centeredReal F (red ∘ x))^2
  have outer {j : ℕ} (x : Vec (𝓞 K) j) (hx : cutoffProduct b u t x ≠ 0) :
      ∀ i, integralWidth (x i : K) (M*B) := htB ▸ (hcut j t ht).2.2 x hx
  obtain ⟨J, hJ, _⟩ := cutoffGrid (K := K) m hB hM
  obtain ⟨T, hT, hcard⟩ := cutoffGrid (K := K) s hB hM
  let e := Fin.appendEquiv (α := 𝓞 K) m s
  let grid := (J ×ˢ T).map e.toEmbedding
  have happ (x : Vec (𝓞 K) (m+s)) : Fin.append (front x : Vec (𝓞 K) m) (back x : Vec (𝓞 K) s) = x := by
    funext i
    cases i using Fin.addCases <;> simp [front, back]
  have hsub : f.support ⊆ grid := by
    intro x hx
    have hW := left_ne_zero_of_mul (show cutoffProduct b u t x * _ ≠ 0 from hfval x ▸ Finsupp.mem_support_iff.mp hx)
    exact Finset.mem_map.mpr ⟨(front x, back x), Finset.mem_product.mpr
      ⟨(hJ _).mpr (fun i ↦ outer x hW (i.castAdd s)), (hT _).mpr (fun i ↦ outer x hW (i.natAdd m))⟩,
      happ x⟩
  have hgrid : (∑ x ∈ f.support, (f x)^2) ≤ ∑ z ∈ T, ∑ x ∈ J, U (Fin.append x z) := by
    calc
      _ ≤ ∑ x ∈ grid, (f x)^2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      _ = _ := by
        simp only [grid, Finset.sum_map, Finset.sum_product, hfval]
        exact Finset.sum_comm
  let Fs (z : Vec (𝓞 K) s) := freezeTrailing (red ∘ z) F
  have hslice (z : Vec (𝓞 K) s) :
      ∑ x ∈ J, U (Fin.append x z) ≤ C*(B^m/q+q^((m:ℝ)/2)) := by
    obtain ⟨hdeg, hinf⟩ := cubicSlice_atInfinity F hf h₀ (red ∘ z)
    have he := slice Q hQ B t ht hB hlo htB ψ (Fs z) hψ hdeg hc (hinf ▸ hs) outer J
    refine (Finset.sum_le_sum fun x _ ↦ ?_).trans he
    have hr : red ∘ Fin.append x z = Fin.append (red ∘ x) (red ∘ z) := by
      funext i
      cases i using Fin.addCases <;> simp
    have hg : centeredReal F (red ∘ Fin.append x z) = centeredReal (Fs z) (red ∘ x) := by
      simp only [hr, centeredReal, Fs, eval_freezeTrailing]
    have hwz := cutoffProduct_unit b (fun z ↦ (hw z).2) t z
    change U (Fin.append x z) ≤ (cutoffProduct b u t x * centeredReal (Fs z) (red ∘ x))^2
    dsimp only [U]
    rw [cutoffProduct_append, hg, mul_right_comm _ (cutoffProduct b u t z), mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hwz.1 hwz.2)
  have herr := smoothDiagonal_scale (m := m) hB hq hhi hexp
  have hnonneg : 0 ≤ B^m/q + q^((m:ℝ)/2) := by positivity
  calc
    _ ≤ ∑ _z ∈ T, C*(B^m/q+q^((m:ℝ)/2)) := hgrid.trans (Finset.sum_le_sum fun z _ ↦ hslice z)
    _ ≤ D*B^s * (C*(B^m/q+q^((m:ℝ)/2))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hC hnonneg)
    _ ≤ D*B^s * (C*(B^m/q+A*(B^m/q))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_right herr _) hC) (by positivity)
    _ = _ := by rw [pow_add]; dsimp only [q]; ring

end DimensionGrowth
