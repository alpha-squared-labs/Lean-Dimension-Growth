/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Poisson
public import DimensionGrowth.Proofs.ExponentialSums.Differencing.Displacement
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeAnnuli
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The absolute Poisson budget before reduction of the frequencies. -/

public noncomputable section
open NumberField FourierTransform
open scoped Classical SchwartzMap nonZeroDivisors

namespace DimensionGrowth

private theorem dyadicCover {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∃ s : ℕ, ∀ i, 1+|x i| < (2:ℝ)^(s+1) := by
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (1+‖x‖) (by norm_num : (1:ℝ) < 2)
  exact ⟨s, fun i ↦ (add_le_add_right (by simpa using norm_le_pi_norm x i) 1).trans_lt
    (hs.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ s)))⟩

private def dyadicLevel {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℕ := Nat.find (dyadicCover x)

private theorem dyadicLevel_spec {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (∀ i, 1+|x i| < (2:ℝ)^(dyadicLevel x+1)) ∧
    (dyadicLevel x = 0 ∨ ∃ i, (2:ℝ)^(dyadicLevel x) ≤ 1+|x i|) := by
  refine ⟨Nat.find_spec (dyadicCover x), ?_⟩
  cases h : dyadicLevel x with
  | zero => exact Or.inl rfl
  | succ s =>
    have hmin := Nat.find_min (dyadicCover x) (show s < dyadicLevel x by omega)
    simpa only [not_forall, not_lt] using (Or.inr hmin :
      s+1 = 0 ∨ ¬∀ i, 1+|x i| < (2:ℝ)^(s+1))

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-- The averaged Poisson coefficient includes both inverse powers. The product
Fourier estimate gives t^(n [K:ℚ]) = B^n before division by (L N(Q))^n. -/
theorem normalizedPoissonWeight_annulus (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K))
    (w : 𝓢(ℝ, ℂ)) (a : ℕ) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ (Q : Ideal (𝓞 K)) (B L t : ℝ) (ht : 0 < t),
      0 < L → t^(Module.finrank ℚ K) = B → B*L ≤ (Q.absNorm:ℝ) →
      ∀ (h : Vec (𝓞 K) n) (y : Vec (dualIdeal Q) n) (s : ℕ),
        (s = 0 ∨ ∃ i j, (2:ℝ)^s ≤ 1+t*|basisTrace b (y i) j|) →
        ‖normalizedPoissonWeight b w Q L t ht h y‖ ≤
          W*L^(-(2*n:ℤ))*(2:ℝ)^(-((s*a:ℕ):ℤ)) := by
  let d := Module.finrank ℚ K
  obtain ⟨C, hC, hdec⟩ := productCorrelationFourier_annulus w a
  refine ⟨C^(n*d), one_le_pow₀ hC, ?_⟩
  intro Q B L t ht hL htB hQ h y s hs
  have hB : 0 < B := htB ▸ pow_pos ht _
  have hq := (mul_pos hB hL).trans_le hQ
  let I := Fin n × Fin d
  let u (i : I) := (b.equivFun (h i.1) i.2 : ℝ)
  let ξ (i : I) := basisTrace b (y i.1) i.2
  have hrad : s = 0 ∨ ∃ i : I, (2:ℝ)^s ≤ 1+t*|ξ i| :=
    hs.imp_right fun ⟨i,j,hij⟩ ↦ ⟨(i,j), hij⟩
  have hprod := hdec t ht u ξ s hrad
  simp only [I, Fintype.prod_prod_type, Fintype.card_prod, Fintype.card_fin, u, ξ] at hprod
  have hscale : (C*t)^(n*d)/(L^n*(Q.absNorm:ℝ)^n) ≤ C^(n*d)*L^(-(2*n:ℤ)) := calc
    _ ≤ (C*t)^(n*d)/(L^n*(B*L)^n) := by
      apply div_le_div_of_nonneg_left (pow_nonneg (mul_nonneg (zero_le_one.trans hC) ht.le) _)
        (by positivity)
      gcongr
    _ = _ := by
      rw [mul_pow, Nat.mul_comm n d, pow_mul t, htB, mul_pow, zpow_neg,
        ← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_mul, zpow_natCast, pow_mul]
      field_simp
      ring
  unfold normalizedPoissonWeight
  rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  have hcast : ‖(Q.absNorm:ℂ)‖ = (Q.absNorm:ℝ) := by simp
  rw [hcast]
  calc
    _ ≤ (C*t)^(n*d)*(2:ℝ)^(-((s*a:ℕ):ℤ))/(L^n*(Q.absNorm:ℝ)^n) :=
      div_le_div_of_nonneg_right hprod (by positivity)
    _ = _ := mul_div_right_comm ..
    _ ≤ _ := mul_le_mul_of_nonneg_right hscale (by positivity)

/-- Counts on an arbitrary finite part of one actual lattice annulus. For a
nonempty joint fibre one of its own lifts gives all the inverse-different cosets. -/
private theorem poissonAnnulus_counts (P Q : Ideal (𝓞 K)) (hQ : Q ≠ ⊥)
    (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (hp : ψ.IsPrimitive) (H : Finset (Vec (𝓞 K) n))
    (F : Finset (H × Vec (dualIdeal Q) n)) (coords : K → Prop) {T X Y Z : ℝ}
    (hT : 0 ≤ T) (hZ : 0 ≤ Z) (hPQ : IsCoprime P Q)
    (hN : 2^(Module.finrank ℚ K)*T < (P.absNorm:ℝ)*Q.absNorm)
    (hH : ∀ h ∈ H, ∀ i, h i ∈ P ∧ integralWidth (h i:K) T)
    (hF : ∀ z ∈ F, ∀ i, coords (z.2 i))
    (hPcount : CardBound {x : 𝓞 K | x ∈ P ∧ integralWidth (x:K) T} X)
    (hQcount : CardBound {x : K | x ∈ dualIdeal Q ∧ coords x} Y)
    (hcoset : ∀ u : K, CardBound {x : K | x-u ∈ FractionalIdeal.dual ℤ ℚ
      (1 : FractionalIdeal (𝓞 K)⁰ K) ∧ coords x} Z) :
    let red := fun z : H × Vec (dualIdeal Q) n ↦ poissonResidue Q hQ ψ hp z.1.val z.2
    (∀ i, ((F.image (fun z ↦ red z i)).card : ℝ) ≤ max X Y) ∧
      ∀ v, ((F.filter (fun z ↦ red z = v)).card : ℝ) ≤ Z^n := by
  intro red
  constructor
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)
    · simp only [red, poissonResidue, Fin.append_left]
      exact (coordinateImage_card F (fun z ↦ z.1.val i) (Ideal.Quotient.mk Q) hPcount
        (fun z _ ↦ hH z.1.val z.1.property i)).trans (le_max_left ..)
    · let g (x : K) := if hx : x ∈ dualIdeal Q then traceFrequency Q hQ ψ hp x hx else 0
      have he (z : H × Vec (dualIdeal Q) n) : red z (i.natAdd n) = g (z.2 i) := by
        simp only [red, poissonResidue, Fin.append_right, g]
        split <;> rename_i hx
        · rfl
        · exact (hx (z.2 i).property).elim
      simp only [he]
      exact (coordinateImage_card F (fun z ↦ (z.2 i:K)) g hQcount
        (fun z hz ↦ ⟨(z.2 i).property, hF z hz i⟩)).trans (le_max_right ..)
  · intro v
    let J := F.filter (fun z ↦ red z = v)
    change (J.card : ℝ) ≤ Z^n
    rcases J.eq_empty_or_nonempty with hJ | ⟨p, hpJ⟩
    · simpa [hJ] using pow_nonneg hZ n
    have same {z z' : H × Vec (dualIdeal Q) n} (hz : z ∈ J) (hz' : z' ∈ J) : red z = red z' :=
      (Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm
    let G (i : Fin n) := (hcoset (p.2 i)).1.toFinset
    have hc : J.card ≤ (Fintype.piFinset G).card := by
      apply Finset.card_le_card_of_injOn (fun z i ↦ (z.2 i:K))
      · intro z hz
        refine Fintype.mem_piFinset.mpr (fun i ↦ (hcoset (p.2 i)).1.mem_toFinset.mpr ⟨?_, ?_⟩)
        · apply (traceFrequency_eq_iff Q hQ ψ hp _ _ (z.2 i).property (p.2 i).property).mp
          simpa only [red, poissonResidue, Fin.append_right] using congrFun (same hz hpJ) (i.natAdd n)
        · exact hF z (Finset.mem_filter.mp hz).1 i
      · intro z hz z' hz' heq
        refine Prod.ext (Subtype.ext (funext fun i ↦ ?_)) (funext fun i ↦ Subtype.ext (congrFun heq i))
        apply reduction_injective_on_coset P Q 0 hT hPQ hN
        · simpa using hH z.1.val z.1.property i
        · simpa using hH z'.1.val z'.1.property i
        · simpa only [red, poissonResidue, Fin.append_left] using congrFun (same hz hz') (i.castAdd n)
    calc
      (J.card:ℝ) ≤ (Fintype.piFinset G).card := by exact_mod_cast hc
      _ = ∏ i, ((G i).card:ℝ) := by rw [Fintype.card_piFinset, Nat.cast_prod]
      _ ≤ ∏ _i : Fin n, Z := Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
        (fun i _ ↦ by simpa only [G, ← Set.ncard_eq_toFinset_card] using (hcoset (p.2 i)).2)
      _ = _ := by simp

private theorem sum_by_level {α : Type*} (U : Finset α) (level : α → ℕ) (f : α → ℝ) :
    (∑ z ∈ U, f z) = ∑' s, ∑ z ∈ U.filter (fun z ↦ level z = s), f z := by
  rw [tsum_eq_sum (s := U.image level)]
  · exact (Finset.sum_fiberwise_of_maps_to (fun z hz ↦ Finset.mem_image_of_mem level hz) f).symm
  · intro s hs
    have hempty : U.filter (fun z ↦ level z = s) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hs (Finset.mem_image.mpr ⟨z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩)
    rw [hempty, Finset.sum_empty]

/-- Passage from an actual prime norm in [B L, 2 B L] to the exponent
test of the two-prime differencing estimate, valid for positive and negative local exponents. -/
theorem dyadicPrime_budget_exponent {B θ q β : ℝ} (hB : 1 ≤ B) {j n : ℕ}
    (hlo : B*B^θ ≤ q) (hhi : q ≤ 2*B*B^θ)
    (hexp : (1+θ)*β-θ*j ≤ n-3-θ) :
    q^β*(B^θ)^(-(j:ℤ)) ≤ max 1 ((2:ℝ)^β)*B^((n:ℝ)-3-θ) := by
  have hB0 := zero_lt_one.trans_le hB
  have hL := Real.rpow_pos_of_pos hB0 θ
  have hq := (mul_pos hB0 hL).trans_le hlo
  have hscale : B^(1+θ) = B*B^θ := by rw [Real.rpow_add hB0, Real.rpow_one]
  have hpow : q^β ≤ max 1 ((2:ℝ)^β)*(B^(1+θ))^β := by
    rw [hscale]
    rcases le_total 0 β with hp | hp
    · calc
        _ ≤ (2*(B*B^θ))^β := Real.rpow_le_rpow hq.le (by linarith only [hhi]) hp
        _ = (2:ℝ)^β*(B*B^θ)^β := Real.mul_rpow (by norm_num) (mul_nonneg hB0.le hL.le)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
    · exact (Real.rpow_le_rpow_of_nonpos (mul_pos hB0 hL) hlo hp).trans
        (le_mul_of_one_le_left (by positivity) (le_max_left ..))
  calc
    _ ≤ (max 1 ((2:ℝ)^β)*(B^(1+θ))^β)*(B^θ)^(-(j:ℤ)) :=
      mul_le_mul_of_nonneg_right hpow (zpow_nonneg hL.le _)
    _ = max 1 ((2:ℝ)^β)*B^((1+θ)*β-θ*j) := by
      rw [mul_assoc, ← Real.rpow_mul_intCast hB0.le, ← Real.rpow_mul hB0.le, ← Real.rpow_add hB0]
      push_cast
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB hexp)
      (zero_le_one.trans (le_max_left ..))

/-- The displacement and frequency budget for actual integral displacements and all frequencies of
the trace-dual lattice. Uniform bounds for finite truncations give absolute summability without
requiring reduction to be injective on remote annuli. -/
theorem arithmeticDisplacementBudget_of_boxes (boxes : Claim.boxesAndGrid) :
    Claim.arithmeticDisplacementBudget := by
  intro K _ _ n c b w M β hM
  let d := Module.finrank ℚ K
  let a := 2*n*d+2+n*d
  obtain ⟨G, hG, hpack⟩ := arithmeticAnnulus_packing b M hM
  obtain ⟨W, _, hweight⟩ := normalizedPoissonWeight_annulus (n := n) b w a
  let G' := G*(2:ℝ)^d
  let A := max (max M W) (max G' (G'^n))
  have hMA : M ≤ A := (le_max_left ..).trans (le_max_left ..)
  have hWA : W ≤ A := (le_max_right ..).trans (le_max_left ..)
  have hGA : G' ≤ A := (le_max_left ..).trans (le_max_right ..)
  have hGA' : G'^n ≤ A := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨C₀, hbudget⟩ := displacementBudget_with_fibres boxes n d c (n*d) A (hM.trans hMA)
  let D := max 0 C₀
  let E := max 1 ((2:ℝ)^β)
  have hD : 0 ≤ D := le_max_left ..
  have hE : 1 ≤ E := le_max_left ..
  refine ⟨D*E, mul_nonneg hD (zero_le_one.trans hE), ?_⟩
  intro B θ t ht hB hθ hθ' htB L P Q _ _ hQ hP hPQ hPL hlo hhi hN
  let := Ideal.Quotient.field Q
  intro ψ hψ H hH S j v hS hj hsupp hv term
  let T := H × Vec (dualIdeal Q) n
  let red (z : T) := poissonResidue Q hQ ψ (AddChar.IsPrimitive.of_ne_one hψ) z.1.val z.2
  let coeff (z : T) := normalizedPoissonWeight b w Q L t ht z.1.val z.2
  let traceCoords (z : T) (ij : Fin n × Fin d) := t*basisTrace b (z.2 ij.1) ij.2
  let level (z : T) := dyadicLevel (traceCoords z)
  let Y := (Q.absNorm:ℝ)^β
  let u (x) := v x / (Y:ℂ)
  let f (z : T) := ‖coeff z‖*‖u (red z)‖
  have hB1 : 1 ≤ B := by linarith
  have hB0 := zero_lt_one.trans_le hB1
  have hL1 : 1 ≤ L := Real.one_le_rpow hB1 hθ.le
  have hL := zero_lt_one.trans_le hL1
  have hY : 0 < Y := Real.rpow_pos_of_pos ((mul_pos hB0 hL).trans_le hlo) β
  have hu (x) : ‖u x‖ = ‖v x‖/Y := by
    simp only [u, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
  have hub (x) : ‖u x‖ ≤ A*(B^(1+θ))^(0:ℝ) := by
    rw [hu, Real.rpow_zero, mul_one]
    exact ((div_le_iff₀ hY).mpr (hv x)).trans hMA
  have hus (x) (hx : ¬geomGrid S x) : u x = 0 := by simp [u, hsupp x hx]
  have hfinite (U : Finset T) : (∑ z ∈ U, f z) ≤ D*L^(-(j:ℤ)) := by
    let F (s : ℕ) := U.filter (fun z ↦ level z = s)
    have radius (s : ℕ) : ((2:ℝ)^(s+1))^d = 2^d*2^(s*d) := by
      rw [pow_succ, mul_pow, ← pow_mul, mul_comm]
    have counts (s : ℕ) :
        (∀ i, (((F s).image (fun z ↦ red z i)).card:ℝ) ≤ A*(2:ℝ)^(s*d)*L) ∧
        ∀ x, (((F s).filter (fun z ↦ red z = x)).card:ℝ) ≤ A*(2:ℝ)^(s*(n*d)) := by
      let R := (2:ℝ)^(s+1)
      have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
      obtain ⟨hpc, hqc, hdc⟩ := hpack P Q B L R t hP hQ hB1 hL1 hR ht htB hPL hhi
      let coords (y : K) := ∀ j, (|Algebra.trace ℚ K (y*(b j:K))|:ℚ) ≤ R/t
      have houter (z) (hz : z ∈ F s) (i) : coords (z.2 i) := by
        intro j
        have h := (dyadicLevel_spec (traceCoords z)).1 (i,j)
        change 1+|t*basisTrace b (z.2 i) j| < (2:ℝ)^(level z+1) at h
        rw [(Finset.mem_filter.mp hz).2, abs_mul, abs_of_pos ht] at h
        rw [Rat.cast_abs]
        apply (le_div_iff₀ ht).mpr
        change |basisTrace b (z.2 i) j| * t ≤ (2:ℝ)^(s+1)
        linarith
      obtain ⟨hgrid, hfibre⟩ := poissonAnnulus_counts P Q hQ ψ (AddChar.IsPrimitive.of_ne_one hψ)
        H (F s) coords (mul_nonneg (zero_le_one.trans hM) hB0.le)
        (mul_nonneg (zero_le_one.trans hG) (pow_nonneg (zero_le_one.trans hR) _))
        hPQ hN hH houter hpc hqc hdc
      have hGR : G*R^d = G'*(2:ℝ)^(s*d) := by
        rw [show R^d = _ from radius s, ← mul_assoc]
      constructor
      · intro i
        apply (hgrid i).trans (max_le ?_ ?_)
        · apply mul_le_mul_of_nonneg_right _ hL.le
          exact ((le_mul_of_one_le_right (zero_le_one.trans hG) (one_le_pow₀ (by norm_num))).trans
            hGA).trans (le_mul_of_one_le_right (zero_le_one.trans (hM.trans hMA)) (one_le_pow₀ (by norm_num)))
        · rw [← mul_assoc, hGR]
          gcongr
      · intro x
        apply (hfibre x).trans
        rw [hGR, mul_pow, ← pow_mul, Nat.mul_right_comm s d n, Nat.mul_assoc]
        gcongr
    have hw (s z) (hz : z ∈ F s) : ‖coeff z‖ ≤ A*L^(-(2*n:ℤ))*(2:ℝ)^(-((s*a:ℕ):ℤ)) := by
      have hinner := (dyadicLevel_spec (traceCoords z)).2
      have hlevel := (Finset.mem_filter.mp hz).2
      change level z = 0 ∨ ∃ i, (2:ℝ)^(level z) ≤ 1+|traceCoords z i| at hinner
      rw [hlevel] at hinner
      apply (hweight Q B L t ht hL htB hlo z.1.val z.2 s (hinner.imp_right ?_)).trans
      · gcongr
      · rintro ⟨⟨i,j⟩, hij⟩
        exact ⟨i, j, by simpa only [traceCoords, abs_mul, abs_of_pos ht] using hij⟩
    have hb := hbudget (𝓞 K ⧸ Q) S j 0 θ B hS hj hB hθ hθ' F red (fun _ ↦ coeff) u
      (fun s ↦ (counts s).1) (fun s ↦ (counts s).2) hw hus hub
    rw [sum_by_level U level f]
    exact (show (∑' s, ∑ z ∈ F s, f z) ≤ C₀*L^(-(j:ℤ)) by
      simpa only [Real.rpow_zero, mul_one] using hb.2.1).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (zpow_nonneg hL.le _))
  have hf : Summable f := summable_of_sum_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hfinite
  have heq : term = fun z ↦ f z * Y := by
    funext z
    change ‖coeff z‖*‖v (red z)‖ = (‖coeff z‖*‖u (red z)‖)*Y
    rw [hu, mul_assoc, div_mul_cancel₀ _ hY.ne']
  rw [heq, tsum_mul_right]
  have htotal : (∑' z, f z)*Y ≤ D*(Y*L^(-(j:ℤ))) := by
    simpa only [mul_assoc, mul_comm (L^(-(j:ℤ))) Y] using
      mul_le_mul_of_nonneg_right (hf.tsum_le_of_sum_le hfinite) hY.le
  refine ⟨hf.mul_right Y, htotal.trans ?_, fun hexp ↦ htotal.trans ?_⟩
  · change D*(Y*L^(-(j:ℤ))) ≤ D*E*Y*L^(-(j:ℤ))
    rw [← mul_assoc D Y]
    gcongr
    exact le_mul_of_one_le_right hD hE
  · rw [mul_assoc D E]
    exact mul_le_mul_of_nonneg_left (dyadicPrime_budget_exponent hB1 hlo hhi hexp) hD

/-- The sum of the absolute Fourier weights of one fixed shift, normalized
only by the ideal norm. For N(Q) ≥ B it is bounded independently of Q, B
and the shift. This is the completion estimate used in the smooth directions
in the count using smooth cubic slices. -/
theorem fixedShiftFourierMass (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K))
    (w : 𝓢(ℝ, ℂ)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Ideal (𝓞 K)) (B t : ℝ) (ht : 0 < t),
      Q ≠ ⊥ → 1 ≤ B → B ≤ (Q.absNorm : ℝ) → t^(Module.finrank ℚ K) = B →
      ∀ h : Vec (𝓞 K) n,
        let f (y : Vec (dualIdeal Q) n) := ‖normalizedPoissonWeight b w Q 1 t ht h y‖
        Summable f ∧ (∑' y, f y) ≤ C := by
  let d := Module.finrank ℚ K
  let a := n*d+1
  obtain ⟨W, hW, decay⟩ := productCorrelationFourier_annulus w a
  obtain ⟨A, hA, pack⟩ := arithmeticAnnulus_packing b 1 le_rfl
  let G := A*(2:ℝ)^d
  let C := G^n*W^(n*d)
  have hG : 0 ≤ G := mul_nonneg (zero_le_one.trans hA) (by positivity)
  have hC : 0 ≤ C := mul_nonneg (pow_nonneg hG _) (pow_nonneg (zero_le_one.trans hW) _)
  refine ⟨2*C, by positivity, ?_⟩
  intro Q B t ht hQ hB hq htB h f
  let q := (Q.absNorm:ℝ)
  let L := q/B
  have hBpos := zero_lt_one.trans_le hB
  have hqpos : 0 < q := hBpos.trans_le hq
  have hL : 1 ≤ L := (one_le_div hBpos).mpr hq
  have hLpos := zero_lt_one.trans_le hL
  have hBL : B*L = q := by dsimp only [L]; field_simp
  let tr (y : Vec (dualIdeal Q) n) (ij : Fin n × Fin d) := t*basisTrace b (y ij.1) ij.2
  let level (y : Vec (dualIdeal Q) n) := dyadicLevel (tr y)
  have hfinite (U : Finset (Vec (dualIdeal Q) n)) : ∑ y ∈ U, f y ≤ 2*C := by
    let E (s : ℕ) := U.filter (fun y ↦ level y = s)
    have each (s : ℕ) : ∑ y ∈ E s, f y ≤ C*(1/2:ℝ)^s := by
      let R := (2:ℝ)^(s+1)
      have hcard := (pack Q Q B L R t hQ hQ hB hL (one_le_pow₀ (by norm_num)) ht htB
        (hq.trans (le_mul_of_one_le_right hqpos.le hL)) (by rw [mul_assoc 2 B L, hBL]; linarith)).2.1
      let S := hcard.1.toFinset
      have hcoord (y) (hy : y ∈ E s) (i : Fin n) : (y i : K) ∈ S := by
        apply hcard.1.mem_toFinset.mpr
        refine ⟨(y i).property, ?_⟩
        intro j
        have hu := (dyadicLevel_spec (tr y)).1 (i,j)
        change 1+|t*basisTrace b (y i) j| < (2:ℝ)^(level y+1) at hu
        rw [(Finset.mem_filter.mp hy).2, abs_mul, abs_of_pos ht] at hu
        rw [Rat.cast_abs]
        apply (le_div_iff₀ ht).mpr
        change |basisTrace b (y i) j| * t ≤ (2:ℝ)^(s+1)
        linarith
      have hnum : ((E s).card : ℝ) ≤ (G^n*L^n)*(2:ℝ)^(s*(n*d)) := by
        have hinj : (E s).card ≤ (Fintype.piFinset (fun _ : Fin n ↦ S)).card :=
          Finset.card_le_card_of_injOn (fun (y : Vec (dualIdeal Q) n) i ↦ (y i : K))
            (fun y hy ↦ Fintype.mem_piFinset.mpr (hcoord y hy))
            (fun _ _ _ _ he ↦ funext fun i ↦ Subtype.ext (congrFun he i))
        rw [Fintype.card_piFinset_const] at hinj
        have hS : (S.card : ℝ) ≤ A*(R^d*L) := by
          simpa only [S, ← Set.ncard_eq_toFinset_card] using hcard.2
        refine (show ((E s).card:ℝ) ≤ (S.card : ℝ)^n by exact_mod_cast hinj).trans
          ((pow_le_pow_left₀ (by positivity) hS n).trans_eq ?_)
        rw [show R^d = (2:ℝ)^d*(2:ℝ)^(s*d) by dsimp only [R]; rw [pow_succ, mul_pow, ← pow_mul, mul_comm]]
        dsimp only [G]
        simp only [mul_pow, ← pow_mul]
        rw [Nat.mul_right_comm s d n, ← Nat.mul_assoc]
        ring
      have hterm (y) (hy : y ∈ E s) : f y ≤ W^(n*d)/L^n*(2:ℝ)^(-((s*a:ℕ):ℤ)) := by
        let u (ij : Fin n × Fin d) := (b.equivFun (h ij.1) ij.2:ℝ)
        let ξ (ij : Fin n × Fin d) := basisTrace b (y ij.1) ij.2
        have hinner := (dyadicLevel_spec (tr y)).2
        change level y = 0 ∨ ∃ ij, (2:ℝ)^(level y) ≤ 1+|tr y ij| at hinner
        rw [(Finset.mem_filter.mp hy).2] at hinner
        have hp := decay t ht u ξ s (by simpa only [tr, ξ, abs_mul, abs_of_pos ht] using hinner)
        simp only [Fintype.prod_prod_type, Fintype.card_prod, Fintype.card_fin, u, ξ] at hp
        change ‖normalizedPoissonWeight b w Q 1 t ht h y‖ ≤ _
        rw [normalizedPoissonWeight, Complex.ofReal_one, one_pow, one_mul, norm_div, norm_pow,
          Complex.norm_natCast]
        refine (div_le_div_of_nonneg_right hp (by positivity)).trans_eq ?_
        rw [mul_pow, mul_div_right_comm, Nat.mul_comm n d, pow_mul t, htB]
        rw [← show B*L = (Q.absNorm:ℝ) from hBL, mul_pow]
        field_simp
      have hdy : (2:ℝ)^(s*(n*d))*(2:ℝ)^(-((s*a:ℕ):ℤ)) = (1/2:ℝ)^s := by
        rw [zpow_neg, zpow_natCast, show s*a = s*(n*d)+s by dsimp [a]; ring, pow_add, one_div, inv_pow]
        field_simp
      calc
        _ ≤ ∑ _y ∈ E s, W^(n*d)/L^n*(2:ℝ)^(-((s*a:ℕ):ℤ)) := Finset.sum_le_sum hterm
        _ ≤ ((G^n*L^n)*(2:ℝ)^(s*(n*d))) * (W^(n*d)/L^n*(2:ℝ)^(-((s*a:ℕ):ℤ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hnum (mul_nonneg (by positivity) (by positivity))
        _ = _ := by rw [← hdy]; dsimp only [C]; field_simp
    rw [sum_by_level U level f]
    have hgeo := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left C
    have hsum := Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)) each hgeo
    apply (hsum.tsum_le_tsum each hgeo).trans_eq
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hs := summable_of_sum_le (fun y ↦ norm_nonneg _) hfinite
  exact ⟨hs, hs.tsum_le_of_sum_le hfinite⟩

end DimensionGrowth
