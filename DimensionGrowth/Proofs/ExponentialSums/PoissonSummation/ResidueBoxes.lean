/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Reductions
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.RingTheory.DedekindDomain.Different

/-! Packing in an ideal coset and injectivity of a second reduction (the two-prime differencing estimate). -/

public noncomputable section
open NumberField
open scoped nonZeroDivisors BigOperators

namespace DimensionGrowth

theorem absNorm_span_eq_abs_fieldNorm {K : Type} [Field K] [NumberField K] (a : 𝓞 K) :
    ((Ideal.span {a}).absNorm : ℝ) = |(Algebra.norm ℚ (a:K) : ℚ)| := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, ← Algebra.coe_norm_int]
  norm_cast

/-- The absolute ideal norm of an integral point is bounded by its relative width. -/
theorem norm_le_relativeWidth {K : Type} [Field K] [NumberField K] {W : ℝ}
    (hW : 0 ≤ W) (a : 𝓞 K) (size : integralWidth (a : K) W) : ((Ideal.span {a}).absNorm : ℝ) ≤ W := by
  let r := Module.finrank ℚ K
  let T := W^((r:ℝ)⁻¹)
  have nt : 0 ≤ T := Real.rpow_nonneg hW _
  have power : T^r = W := Real.rpow_inv_natCast_pow hW Module.finrank_pos.ne'
  have localSize (v : InfinitePlace K) : v (a:K) ≤ T :=
    le_of_pow_le_pow_left₀ Module.finrank_pos.ne' nt ((size.2 v).trans_eq power.symm)
  rw [absNorm_span_eq_abs_fieldNorm,← InfinitePlace.prod_eq_abs_norm]
  calc
    _ ≤ ∏ v : InfinitePlace K, T^v.mult := Finset.prod_le_prod₀
      (fun v _ ↦ pow_nonneg (apply_nonneg ..) _) (fun v _ ↦ pow_le_pow_left₀ (apply_nonneg ..) (localSize v) _)
    _ = W := by rw [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq,power]

private theorem fieldNorm_difference_le {K : Type} [Field K] [NumberField K] {B : ℝ}
    {x y : K} (hB : 0 ≤ B)
    (hx : ∀ v : InfinitePlace K, (v x)^(Module.finrank ℚ K) ≤ B)
    (hy : ∀ v : InfinitePlace K, (v y)^(Module.finrank ℚ K) ≤ B) :
    (|(Algebra.norm ℚ (x-y))| : ℚ) ≤ (2^(Module.finrank ℚ K)*B : ℝ) := by
  let r := Module.finrank ℚ K
  have hr : 0 < r := Module.finrank_pos
  let R := B^((r:ℝ)⁻¹)
  have hR : 0 ≤ R := Real.rpow_nonneg hB _
  have hpow : R^r = B := Real.rpow_inv_natCast_pow hB hr.ne'
  have hv (v : InfinitePlace K) : v (x-y) ≤ 2*R := by
    have hxv := le_of_pow_le_pow_left₀ hr.ne' hR ((hx v).trans_eq hpow.symm)
    have hyv := le_of_pow_le_pow_left₀ hr.ne' hR ((hy v).trans_eq hpow.symm)
    exact (v.val.sub_le_add _ _).trans (by change v x+v y ≤ _; linarith)
  calc
    _ = ∏ v : InfinitePlace K, v (x-y)^v.mult := by rw [InfinitePlace.prod_eq_abs_norm]
    _ ≤ ∏ v : InfinitePlace K, (2*R)^v.mult := Finset.prod_le_prod₀
      (fun v _ ↦ pow_nonneg (apply_nonneg ..) _) (fun v _ ↦ pow_le_pow_left₀ (apply_nonneg ..) (hv v) _)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, mul_pow, hpow]

/-- Every integral difference in the relative box has absolute ideal norm at most 2^[K:ℚ] B. -/
theorem absNorm_difference_le {K : Type} [Field K] [NumberField K] {B : ℝ}
    {x y : 𝓞 K} (hB : 0 ≤ B) (hx : integralWidth (x:K) B) (hy : integralWidth (y:K) B) :
    ((Ideal.span {x-y}).absNorm : ℝ) ≤ 2^(Module.finrank ℚ K)*B := by
  rw [absNorm_span_eq_abs_fieldNorm, RingOfIntegers.coe_eq_algebraMap, map_sub]
  exact_mod_cast fieldNorm_difference_le hB hx.2 hy.2

/-- A nonzero element of a fractional ideal has absolute field norm at least
the absolute ideal norm. The quotient of its principal ideal by I is integral. -/
private theorem fractionalNorm_le {K : Type} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {z : K} (hz : z ∈ I.val) (hz0 : z ≠ 0) :
    FractionalIdeal.absNorm I.val ≤ |Algebra.norm ℚ z| := by
  let T := FractionalIdeal.spanSingleton (𝓞 K)⁰ z
  have hle : T ≤ I.val := FractionalIdeal.spanSingleton_le_iff_mem.mpr hz
  have hJ : T*↑I⁻¹ ≤ 1 := calc
    _ ≤ I.val*↑I⁻¹ := mul_le_mul_left hle _
    _ = 1 := I.mul_inv
  obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hJ
  have hprod : (J : FractionalIdeal (𝓞 K)⁰ K)*I.val = T := by rw [hJ, mul_assoc, I.inv_mul, mul_one]
  have hJ0 : J ≠ ⊥ := by
    rintro rfl
    exact hz0 (by simpa [T] using hprod.symm)
  have h := congrArg FractionalIdeal.absNorm hprod
  rw [map_mul, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.absNorm_span_singleton] at h
  exact (le_mul_of_one_le_left (FractionalIdeal.absNorm_nonneg _) (by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ0))).trans_eq h

/-- The near frequencies of the two-prime differencing estimate inject modulo the fixed inverse different
once the diameter is below its norm. The lemma applies to any fractional ideal. -/
theorem fractionalReduction_injective {K : Type} [Field K] [NumberField K]
    (D : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {B : ℝ} (hB : 0 ≤ B)
    (hD : 2^(Module.finrank ℚ K)*B < (FractionalIdeal.absNorm D.val:ℝ)) :
    Set.InjOn (QuotientAddGroup.mk (s := D.val.coeToSubmodule.toAddSubgroup))
      {x : K | ∀ v : InfinitePlace K, (v x)^(Module.finrank ℚ K) ≤ B} := by
  intro x hx y hy heq
  by_contra hne
  have hd : x-y ∈ D.val := QuotientAddGroup.eq_iff_sub_mem.mp heq
  have hlo := fractionalNorm_le D hd (sub_ne_zero.mpr hne)
  exact hD.not_ge ((show (FractionalIdeal.absNorm D.val:ℝ) ≤ (|(Algebra.norm ℚ (x-y))|:ℚ)
    by exact_mod_cast hlo).trans (fieldNorm_difference_le hB hx hy))

private theorem eq_of_difference_mem {K : Type} [Field K] [NumberField K] {B : ℝ}
    {I : Ideal (𝓞 K)} {x y : 𝓞 K} (hB : 0 ≤ B) (hx : integralWidth (x:K) B)
    (hy : integralWidth (y:K) B) (hN : 2^(Module.finrank ℚ K)*B < I.absNorm) (hd : x-y ∈ I) :
    x = y := by
  by_contra hne
  have hm : 0 < (Ideal.span {x-y}).absNorm := Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp (sub_ne_zero.mpr hne)))
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hd))
  have hle : (I.absNorm:ℝ) ≤ (Ideal.span {x-y}).absNorm := by exact_mod_cast Nat.le_of_dvd hm hdiv
  exact hN.not_ge (hle.trans (absNorm_difference_le hB hx hy))

/-- Two points of the same P-coset cannot collide modulo a comaximal Q
when N(P) N(Q) exceeds the norm bound for differences in the original box. -/
theorem reduction_injective_on_coset {K : Type} [Field K] [NumberField K]
    (P Q : Ideal (𝓞 K)) (u : 𝓞 K) {B : ℝ} (hB : 0 ≤ B) (hPQ : IsCoprime P Q)
    (hN : 2^(Module.finrank ℚ K)*B < (P.absNorm:ℝ)*Q.absNorm) :
    Set.InjOn (Ideal.Quotient.mk Q) {x | x-u ∈ P ∧ integralWidth (x:K) B} := by
  intro x hx y hy heq
  have hP : x-y ∈ P := by simpa using P.sub_mem hx.1 hy.1
  apply eq_of_difference_mem (I := P*Q) hB hx.2 hy.2 (by simpa using hN)
  rw [Ideal.mul_eq_inf_of_isCoprime hPQ]
  exact ⟨hP, (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp heq⟩

/-- All translates of every nonzero fractional ideal satisfy the same packing
bound. This applies to the original integral lattice and the trace-dual lattice. -/
theorem fractionalIdealCosetWidth_card {K : Type} [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (u : K) (B : ℝ) (hB : 0 ≤ B) :
    CardBound {x : K | x-u ∈ I.val ∧ ∀ v : InfinitePlace K, (v x)^(Module.finrank ℚ K) ≤ B}
      (3^(Module.finrank ℚ K)*max 1 (B/(FractionalIdeal.absNorm I.val:ℝ))) := by
  let r := Module.finrank ℚ K
  have hr : 0 < r := Module.finrank_pos
  let N : ℝ := FractionalIdeal.absNorm I.val
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I.val)
      (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp I.ne_zero))
  let Z := max 1 (B/N)
  have hZ : 1 ≤ Z := le_max_left ..
  let R := Z^((r:ℝ)⁻¹)
  have hR : 1 ≤ R := Real.one_le_rpow hZ (by positivity)
  have hpow : R^r = Z := Real.rpow_inv_natCast_pow (zero_le_one.trans hZ) hr.ne'
  let m := ⌊2*R⌋₊+1
  have hdiam : 2*R < (m:ℝ) := by simpa [m] using Nat.lt_floor_add_one (2*R)
  have hm : (m:ℝ) ≤ 3*R := by
    have h := Nat.floor_le (by positivity : 0 ≤ 2*R)
    dsimp only [m]
    push_cast
    linarith
  have hbig : 2^r*B < (m:ℝ)^r*N := by
    have hBZ : B ≤ Z*N := (div_le_iff₀ hN).mp (le_max_right ..)
    calc
      _ ≤ 2^r*(Z*N) := mul_le_mul_of_nonneg_left hBZ (by positivity)
      _ = (2*R)^r*N := by rw [mul_pow, hpow, mul_assoc]
      _ < (m:ℝ)^r*N := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hdiam (by positivity) hr.ne') hN
  let H := I.val.coeToSubmodule
  let W := (nsmulAddMonoidHom (α := H) m).range
  have hcard : Nat.card (H ⧸ W) = m^r := by
    rw [← AddSubgroup.index_eq_card]
    exact (AddSubgroup.index_range_nsmul H m).trans (by rw [fractionalIdeal_rank K I, RingOfIntegers.rank])
  let : Finite (H ⧸ W) := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ (Nat.succ_ne_zero _))
  let S := {x : K | x-u ∈ I.val ∧ ∀ v : InfinitePlace K, (v x)^r ≤ B}
  let lift (x : S) : H := ⟨x.val-u, x.property.1⟩
  let red (x : S) : H ⧸ W := QuotientAddGroup.mk (lift x)
  have hinj : Function.Injective red := by
    intro x y h
    obtain ⟨z, hz⟩ := (QuotientAddGroup.eq_iff_sub_mem (N := W) (x := lift x) (y := lift y)).mp h
    change m • z = lift x - lift y at hz
    have heq : (m:K)*(z:K) = x.val-y.val := by
      have h' := congrArg H.subtype hz
      rw [map_nsmul, map_sub] at h'
      simpa [lift, nsmul_eq_mul] using h'
    by_contra hne
    have hz0 : (z:K) ≠ 0 := by
      intro hz0
      exact hne (Subtype.ext (sub_eq_zero.mp (by rw [← heq, hz0, mul_zero])))
    have hlo : N ≤ (|(Algebra.norm ℚ (z:K))|:ℚ) := by
      dsimp only [N]
      exact_mod_cast fractionalNorm_le I z.prop hz0
    have hprod : (|(Algebra.norm ℚ (x.val-y.val))|:ℚ) = (m:ℚ)^r*|Algebra.norm ℚ (z:K)| := by
      rw [← heq, map_mul, Algebra.norm_natCast, abs_mul, abs_of_nonneg (by positivity)]
    have hle := fieldNorm_difference_le hB x.property.2 y.property.2
    rw [hprod, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] at hle
    exact hbig.not_ge ((mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ (m:ℝ)^r)).trans hle)
  have hcnt : S.ncard ≤ m^r := (Nat.card_le_card_of_injective red hinj).trans_eq hcard
  refine ⟨Finite.of_injective red hinj, ?_⟩
  calc
    _ ≤ (m:ℝ)^r := by exact_mod_cast hcnt
    _ ≤ (3*R)^r := pow_le_pow_left₀ (Nat.cast_nonneg _) hm _
    _ = _ := by rw [mul_pow, hpow]

/-- In particular, a single integral congruence class contains at most
3^[K:ℚ] max(1, B/N(I)) scalar coordinates in the relative box. -/
theorem idealCosetWidth_card {K : Type} [Field K] [NumberField K] (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (u : 𝓞 K) (B : ℝ) (hB : 0 ≤ B) :
    CardBound {x : 𝓞 K | x-u ∈ I ∧ integralWidth (x:K) B}
      (3^(Module.finrank ℚ K)*max 1 (B/I.absNorm)) := by
  let J := Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr hI)
  obtain ⟨hfin, hcard⟩ := fractionalIdealCosetWidth_card J (u:K) B hB
  let S := {x : 𝓞 K | x-u ∈ I ∧ integralWidth (x:K) B}
  let T := {x : K | x-(u:K) ∈ J.val ∧ ∀ v : InfinitePlace K, (v x)^(Module.finrank ℚ K) ≤ B}
  let f (x : S) : T := ⟨(x.val:K), by
    have h := FractionalIdeal.mem_coeIdeal_of_mem (P := K) (𝓞 K)⁰ x.property.1
    exact ⟨(map_sub (algebraMap (𝓞 K) K) x.val u) ▸ h, x.property.2.2⟩⟩
  have hinj : Function.Injective f := by
    intro x y h
    have hh : (x.val:K) = (y.val:K) := congrArg (fun t : T ↦ t.val) h
    exact Subtype.ext (IsFractionRing.injective (𝓞 K) K hh)
  let : Finite T := hfin
  refine ⟨Finite.of_injective f hinj, ?_⟩
  have hc : (S.ncard:ℝ) ≤ T.ncard := by exact_mod_cast Nat.card_le_card_of_injective f hinj
  change (T.ncard:ℝ) ≤ 3^(Module.finrank ℚ K)*max 1 (B/(FractionalIdeal.absNorm J.val:ℝ)) at hcard
  simpa only [J, Units.val_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast] using hc.trans hcard

/-- For the actual trace-dual frequency lattice of Q, the denominator
in the packing bound is 1/(N(Q) N(𝔡)). The width B here is the r-th power
of the archimedean frequency radius. -/
theorem traceDualCoordinate_card {K : Type} [Field K] [NumberField K]
    (Q : Ideal (𝓞 K)) (hQ : Q ≠ ⊥) (B : ℝ) (hB : 0 ≤ B) :
    CardBound {x : K | x ∈ FractionalIdeal.dual ℤ ℚ (Q : FractionalIdeal (𝓞 K)⁰ K) ∧
      ∀ v : InfinitePlace K, (v x)^(Module.finrank ℚ K) ≤ B}
      (3^(Module.finrank ℚ K)*max 1 (B*Q.absNorm*(differentIdeal ℤ (𝓞 K)).absNorm)) := by
  let J := FractionalIdeal.dual ℤ ℚ (Q : FractionalIdeal (𝓞 K)⁰ K)
  have hJ : J ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ (FractionalIdeal.coeIdeal_ne_zero.mpr hQ)
  have hD : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) =
      ((differentIdeal ℤ (𝓞 K) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    rw [coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), inv_inv]
  have hnorm : FractionalIdeal.absNorm J =
      ((differentIdeal ℤ (𝓞 K)).absNorm:ℚ)⁻¹ * (Q.absNorm:ℚ)⁻¹ := by
    dsimp only [J]
    rw [FractionalIdeal.dual_eq_mul_inv, hD, map_mul, map_inv₀, map_inv₀,
      FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm]
  have h := fractionalIdealCosetWidth_card (Units.mk0 J hJ) 0 B hB
  simpa only [Units.val_mk0, sub_zero, hnorm, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast,
    div_eq_mul_inv, mul_inv, inv_inv, mul_comm, mul_left_comm, mul_assoc] using h

open scoped Classical in
/-- In a fixed joint residue class the original displacement is unique.
The remaining n frequency coordinates lie in prescribed translates of D.
This counts all lifts, including on annuli where reduction is many-to-one. -/
theorem jointReduction_fibre_card {K : Type} [Field K] [NumberField K] {n : ℕ}
    (P Q : Ideal (𝓞 K)) (D : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (u : Vec (𝓞 K) n)
    (F : Finset (Vec (𝓞 K) n × Vec K n)) {B T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hPQ : IsCoprime P Q) (hN : 2^(Module.finrank ℚ K)*B < (P.absNorm:ℝ)*Q.absNorm)
    (hshift : ∀ z ∈ F, ∀ i, z.1 i-u i ∈ P ∧ integralWidth (z.1 i:K) B)
    (hfreq : ∀ z ∈ F, ∀ i (v : InfinitePlace K), (v (z.2 i))^(Module.finrank ℚ K) ≤ T)
    (h : Vec (𝓞 K ⧸ Q) n) (ℓ : Vec (K ⧸ D.val.coeToSubmodule.toAddSubgroup) n) :
    (((F.filter (fun z ↦ ∀ i, Ideal.Quotient.mk Q (z.1 i) = h i ∧
      QuotientAddGroup.mk (z.2 i) = ℓ i)).card : ℝ)) ≤
      (3^(Module.finrank ℚ K)*max 1 (T/(FractionalIdeal.absNorm D.val:ℝ)))^n := by
  let r := Module.finrank ℚ K
  let A := 3^r*max 1 (T/(FractionalIdeal.absNorm D.val:ℝ))
  let coord (i : Fin n) := {x : K | x-(ℓ i).out ∈ D.val ∧ ∀ v : InfinitePlace K, (v x)^r ≤ T}
  have hc (i : Fin n) : CardBound (coord i) A :=
    fractionalIdealCosetWidth_card D (ℓ i).out T hT
  let G (i : Fin n) := (hc i).1.toFinset
  let fibre := F.filter (fun z ↦ ∀ i, Ideal.Quotient.mk Q (z.1 i) = h i ∧
    QuotientAddGroup.mk (z.2 i) = ℓ i)
  have hcard : fibre.card ≤ (Fintype.piFinset G).card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro z hz
      obtain ⟨hz, hred⟩ := Finset.mem_filter.mp hz
      apply Fintype.mem_piFinset.mpr
      intro i
      apply (hc i).1.mem_toFinset.mpr
      exact ⟨QuotientAddGroup.eq_iff_sub_mem.mp ((hred i).2.trans (Quotient.out_eq _).symm),
        hfreq z hz i⟩
    · intro z hz z' hz' heq
      obtain ⟨hz, hred⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz', hred'⟩ := Finset.mem_filter.mp hz'
      exact Prod.ext (funext fun i ↦ reduction_injective_on_coset P Q (u i) hB hPQ hN
        (hshift z hz i) (hshift z' hz' i) ((hred i).1.trans (hred' i).1.symm)) heq
  calc
    (fibre.card : ℝ) ≤ (Fintype.piFinset G).card := by exact_mod_cast hcard
    _ = ∏ i, ((G i).card : ℝ) := by rw [Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ ∏ _i : Fin n, A := Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
      (fun i _ ↦ by simpa only [G, ← Set.ncard_eq_toFinset_card] using (hc i).2)
    _ = _ := by simp [A, r]

end DimensionGrowth
