/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.Differencing.Differencing
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-! Displacements of the size used in the two-prime difference inequality. -/

public noncomputable section
open NumberField
open MvPolynomial
open scoped Classical

namespace DimensionGrowth

/-- A fixed enlargement of the relative box supplies at least (B/N(P))^n
shifts in P^n. Every pairwise difference is in that enlarged box as well.
Pigeonholing an integral-basis grid works for every nonzero ideal. -/
theorem idealBox_shifts {K : Type} [Field K] [NumberField K]
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (P : Ideal (𝓞 K)), P ≠ ⊥ → ∀ B : ℝ, 1 ≤ B →
      ∃ H : Finset (Vec (𝓞 K) n), 0 ∈ H ∧ (B/(P.absNorm:ℝ))^n ≤ H.card ∧
        ∀ x ∈ H, ∀ y ∈ H, ∀ i, x i-y i ∈ P ∧ integralWidth ((x i-y i : 𝓞 K):K) (C*B) := by
  let d := Module.finrank ℚ K
  let S (v : InfinitePlace K) := ∑ j, v (b j:K)
  let M := 1+∑ v, S v
  have hS (v) : 0 ≤ S v := Finset.sum_nonneg fun _ _ ↦ apply_nonneg ..
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg (fun v _ ↦ hS v))
  have hSM (v) : S v ≤ M := (Finset.single_le_sum (fun v _ ↦ hS v) (Finset.mem_univ v)).trans
    (le_add_of_nonneg_left zero_le_one)
  refine ⟨(2*M)^d, one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) hM), ?_⟩
  intro n P hP B hB
  have hB0 := zero_lt_one.trans_le hB
  let t := B^((d:ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos hB0 _
  have htB : t^d = B := Real.rpow_inv_natCast_pow hB0.le (Nat.ne_of_gt Module.finrank_pos)
  let N := ⌊t⌋₊+1
  let A := Fin d → Fin N
  let point (x : A) := b.equivFun.symm (fun i ↦ ((x i).val : ℤ))
  have hcoord (x : A) (i) : b.equivFun (point x) i = ((x i).val:ℤ) :=
    congrFun (b.equivFun.apply_symm_apply _) i
  have hinj : Function.Injective point := by
    intro x y h
    exact funext fun i ↦ Fin.ext (by
      exact_mod_cast (hcoord x i).symm.trans ((congrArg (fun z ↦ b.equivFun z i) h).trans (hcoord y i)))
  have hplace (x : A) (v : InfinitePlace K) : v (point x:K) ≤ M*t := by
    have hpt : (point x:K) = ∑ j, ((x j).val:K)*(b j:K) := by
      have h := congrArg (algebraMap (𝓞 K) K) (b.sum_equivFun (point x)).symm
      simpa only [map_sum, hcoord, zsmul_eq_mul, map_mul, map_intCast, Int.cast_natCast, map_natCast,
        RingOfIntegers.coe_eq_algebraMap] using h
    rw [hpt]
    calc
      _ ≤ ∑ j, v (((x j).val:K)*(b j:K)) := v.val.sum_le _ _
      _ ≤ ∑ j, t*v (b j:K) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [map_mul, v.map_natCast]
        exact mul_le_mul_of_nonneg_right
          ((show ((x j).val:ℝ) ≤ (⌊t⌋₊:ℝ) by
            exact_mod_cast Nat.le_of_lt_succ (x j).isLt).trans (Nat.floor_le ht.le)) (apply_nonneg ..)
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hSM v) ht.le
  let := Ring.HasFiniteQuotients.finiteQuotient hP
  let := Fintype.ofFinite (𝓞 K ⧸ P)
  let red (x : A) := Ideal.Quotient.mk P (point x)
  have hq : 0 < (P.absNorm:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hP)
  have hsize : Fintype.card (𝓞 K ⧸ P) • (B/(P.absNorm:ℝ)) ≤ Fintype.card A := by
    rw [nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard,
      show (P.absNorm:ℝ)*(B/P.absNorm) = B by field_simp]
    have hBN : B ≤ (N:ℝ)^d := htB ▸ pow_le_pow_left₀ ht.le
      (by simpa only [N, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one t).le) d
    simpa only [A, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using hBN
  obtain ⟨l, hl⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card red hsize
  let F := Finset.univ.filter (fun x ↦ red x = l)
  have hl' : B/(P.absNorm:ℝ) ≤ F.card := hl
  have hF : F.Nonempty := Finset.card_pos.mp (by exact_mod_cast (div_pos hB0 hq).trans_le hl')
  obtain ⟨p, hp⟩ := hF
  let shift (x : A) := point x-point p
  let U := F.image shift
  have h0 : 0 ∈ U := Finset.mem_image.mpr ⟨p, hp, sub_self _⟩
  have hU : B/(P.absNorm:ℝ) ≤ U.card := by
    rwa [show U.card = F.card from Finset.card_image_of_injective _ (fun _ _ h ↦ hinj (sub_left_inj.mp h))]
  let H := Fintype.piFinset (fun _ : Fin n ↦ U)
  refine ⟨H, Fintype.mem_piFinset.mpr (fun _ ↦ h0), ?_, ?_⟩
  · simpa [H, Fintype.card_piFinset] using pow_le_pow_left₀ (div_nonneg hB0.le hq.le) hU n
  · intro x hx y hy i
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hx i)
    obtain ⟨c, hc, hcy⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hy i)
    have hd : x i-y i = point a-point c := by rw [← hax, ← hcy]; dsimp only [shift]; abel
    rw [hd]
    refine ⟨(Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).mp
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm),
      (point a-point c).isIntegral_coe, fun v ↦ ?_⟩
    have hv : v ((point a:K)-(point c:K)) ≤ 2*M*t :=
      (v.val.sub_le_add _ _).trans (by change v (point a:K)+v (point c:K) ≤ _
                                       linarith [hplace a v, hplace c v])
    rw [RingOfIntegers.coe_eq_algebraMap, map_sub]
    exact (pow_le_pow_left₀ (apply_nonneg ..) hv d).trans_eq (by rw [mul_pow, htB])

/-- The number of admissible original vectors in a relative box of width T.
Schwartz--Zippel counts the residue classes and ideal-coset packing counts
their lifts. Only nonvanishing of the reduced polynomial is required. -/
theorem polynomialCongruenceBox_card {K : Type} [Field K] [NumberField K] {n : ℕ}
    (P : Ideal (𝓞 K)) [P.IsMaximal] (hP : P ≠ ⊥) (F : Poly (𝓞 K) n)
    (hF : MvPolynomial.map (Ideal.Quotient.mk P) F ≠ 0) {T : ℝ} (hT : (P.absNorm:ℝ) ≤ T) :
    CardBound {x : Vec (𝓞 K) n | eval x F ∈ P ∧ ∀ i, integralWidth (x i:K) T}
      ((MvPolynomial.map (Ideal.Quotient.mk P) F).totalDegree *
        (3^(Module.finrank ℚ K)*T)^n / (P.absNorm:ℝ)) := by
  let := Ideal.Quotient.field P
  let := Ring.HasFiniteQuotients.finiteQuotient hP
  let := Fintype.ofFinite (𝓞 K ⧸ P)
  let q := P.absNorm
  let d := Module.finrank ℚ K
  let red := Ideal.Quotient.mk P
  let f := MvPolynomial.map red F
  let Z := Finset.univ.filter (fun x : Vec (𝓞 K ⧸ P) n ↦ eval x f = 0)
  have hqN : 0 < q := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hP)
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr hqN
  have hk : Fintype.card (𝓞 K ⧸ P) = q := by rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]
  have hz : Z.card*q ≤ f.totalDegree*q^n := by
    have hsz := schwartz_zippel_totalDegree hF (Finset.univ : Finset (𝓞 K ⧸ P))
    have hpi : Fintype.piFinset (fun _ : Fin n ↦ (Finset.univ : Finset (𝓞 K ⧸ P))) = Finset.univ := by
      ext; simp
    rw [hpi, Finset.card_univ, hk] at hsz
    have hqp : 0 < (q:ℚ≥0) := by exact_mod_cast hqN
    exact_mod_cast (div_le_div_iff₀ (pow_pos hqp _) hqp).mp hsz
  let lift (x : 𝓞 K ⧸ P) := (Ideal.Quotient.mk_surjective x).choose
  have hl (x) : red (lift x) = x := (Ideal.Quotient.mk_surjective x).choose_spec
  let A := 3^d*(T/q)
  have packed (l) : CardBound {x : 𝓞 K | x-lift l ∈ P ∧ integralWidth (x:K) T} A := by
    have hmax : 1 ≤ T/(P.absNorm:ℝ) := (one_le_div hq).mpr hT
    simpa only [A, d, q, max_eq_right hmax] using
      idealCosetWidth_card P hP (lift l) T (hq.le.trans hT)
  let G (l) := (packed l).1.toFinset
  let cell (z : Vec (𝓞 K ⧸ P) n) := Fintype.piFinset (fun i ↦ G (z i))
  let X := {x : Vec (𝓞 K) n | eval x F ∈ P ∧ ∀ i, integralWidth (x i:K) T}
  have hsub : X ⊆ (Z.biUnion cell : Set _) := by
    intro x hx
    refine Finset.mem_biUnion.mpr ⟨red ∘ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact (MvPolynomial.map_eval red x F).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hx.1)
    · apply Fintype.mem_piFinset.mpr
      intro i
      exact (packed _).1.mem_toFinset.mpr ⟨(Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).mp (hl _).symm, hx.2 i⟩
  have hcell (z) : ((cell z).card:ℝ) ≤ A^n := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ Nat.cast_nonneg (G (z i)).card)
        (fun i _ ↦ (show ((G (z i)).card:ℝ) ≤ A by
          simpa only [G, ← Set.ncard_eq_toFinset_card] using (packed (z i)).2))
  have hcover := (Z.biUnion cell).finite_toSet
  have hcount : (X.ncard:ℝ) ≤ ∑ z ∈ Z, ((cell z).card:ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hsub hcover).trans
      (Set.ncard_coe_finset _ ▸ Finset.card_biUnion_le)
  refine ⟨hcover.subset hsub, hcount.trans ?_⟩
  calc
    _ ≤ Z.card*A^n := by simpa using Finset.sum_le_sum (s := Z) (fun z _ ↦ hcell z)
    _ ≤ (f.totalDegree*q^n/q : ℝ)*A^n := by
      apply mul_le_mul_of_nonneg_right ((le_div_iff₀ hq).mpr (by exact_mod_cast hz))
      exact pow_nonneg (mul_nonneg (by positivity) (div_nonneg (hq.le.trans hT) hq.le)) _
    _ = _ := by change _ = (f.totalDegree:ℝ)*(3^d*T)^n/q; dsimp only [A]; rw [mul_pow, div_pow, mul_pow]; field_simp

private theorem width_sub {K : Type} [Field K] [NumberField K] {x y : 𝓞 K} {T : ℝ}
    (hx : integralWidth (x:K) T) (hy : integralWidth (y:K) T) :
    integralWidth ((x-y:𝓞 K):K) (2^(Module.finrank ℚ K)*T) := by
  refine ⟨(x-y).isIntegral_coe, fun v ↦ ?_⟩
  let m := max (v (x:K)) (v (y:K))
  have hm : m^(Module.finrank ℚ K) ≤ T := by
    rcases le_total (v (x:K)) (v (y:K)) with h | h
    · simpa only [m, max_eq_right h] using hy.2 v
    · simpa only [m, max_eq_left h] using hx.2 v
  have hv : v ((x:K)-(y:K)) ≤ 2*m := (v.val.sub_le_add _ _).trans (by
    change v (x:K)+v (y:K) ≤ 2*m
    linarith [le_max_left (v (x:K)) (v (y:K)), le_max_right (v (x:K)) (v (y:K))])
  rw [RingOfIntegers.coe_eq_algebraMap, map_sub]
  exact (pow_le_pow_left₀ (apply_nonneg ..) hv _).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hm (by positivity))

/-- Thinning the shift box by a fixed factor preserves the normalized
difference bound. The support of the function still has width M B. -/
theorem arithmeticTwoPrimeDifference_withRadius (K : Type) [Field K] [NumberField K] (n : ℕ)
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (M : ℝ) (hM : 1 ≤ M) :
    ∃ c ≥ (1:ℝ), ∀ a ≥ (1:ℝ), ∃ C ≥ c, ∀ (P : Ideal (𝓞 K)) [P.IsMaximal], P ≠ ⊥ →
      ∀ B L : ℝ, a ≤ B → 1 ≤ L → (P.absNorm:ℝ)*L ≤ 2*B →
      ∃ H : Finset (Vec (𝓞 K) n), 0 ∈ H ∧ L^n ≤ (2*a)^n*H.card ∧
        let D := H.biUnion (fun u ↦ H.image (fun v ↦ u-v))
        (∀ h ∈ D, ∀ i, h i ∈ P ∧ integralWidth (h i:K) (c*(B/a))) ∧
        ∀ (F : Poly (𝓞 K) n) (f : Vec (𝓞 K) n →₀ ℝ),
          MvPolynomial.map (Ideal.Quotient.mk P) F ≠ 0 →
          (MvPolynomial.map (Ideal.Quotient.mk P) F).totalDegree ≤ 3 →
          (∀ x ∈ f.support, ∀ i, integralWidth (x i:K) (M*B)) →
          let A := {x : Vec (𝓞 K) n | eval x F ∈ P}
          let E := ∑ x ∈ f.support, A.indicator (fun z ↦ f z) x
          |E|^2 ≤ C*B^n/((P.absNorm:ℝ)*L^n)*∑ h ∈ D, |∑ x ∈ f.support, f (x+h)*f x| := by
  obtain ⟨c, hc, shifts⟩ := idealBox_shifts b
  refine ⟨c,hc,?_⟩
  intro a ha
  have pa := zero_lt_one.trans_le ha
  let d := Module.finrank ℚ K
  let U := 2+2^d*max M c
  let k := 3*((3:ℝ)^d*U)^n
  let C := max c ((2*a)^n*k)
  have hU : 2 ≤ U := le_add_of_nonneg_right (mul_nonneg (by positivity)
    (zero_le_one.trans (hM.trans (le_max_left ..))))
  have hC : c ≤ C := le_max_left ..
  refine ⟨C,hC,?_⟩
  intro P _ hP B L hB hL hPL
  have hB0 := pa.trans_le hB
  have hL0 := zero_lt_one.trans_le hL
  let q := (P.absNorm:ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hP))
  obtain ⟨H, h0, hsize, hdiff⟩ := shifts n P hP (B/a) ((one_le_div pa).mpr hB)
  have hlen : L^n ≤ (2*a)^n*H.card := calc
    _ ≤ ((2*a)*(B/a/q))^n := pow_le_pow_left₀ hL0.le (by
      rw [show (2*a)*(B/a/q) = 2*B/q by field_simp]
      exact (le_div_iff₀ hq).mpr (by rwa [mul_comm])) _
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hsize (by positivity)
  refine ⟨H, h0, hlen, ?_⟩
  intro D
  constructor
  · intro h hh i
    obtain ⟨x, hx, hxy⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxy
    exact hdiff x hx y hy i
  · intro F f hF hdeg hf A E
    let total := ∑ h ∈ D, |∑ x ∈ f.support, f (x+h)*f x|
    let occ := {x ∈ A | ∃ u ∈ H, x+u ∈ f.support}
    have htrans (u) (hu : u ∈ H) (i) : u i ∈ P ∧ integralWidth (u i:K) (c*B) := by
      obtain ⟨inP,width⟩ := hdiff u hu 0 h0 i
      simp only [Pi.zero_apply,sub_zero] at inP width
      exact ⟨inP,width.1,fun v ↦ (width.2 v).trans (mul_le_mul_of_nonneg_left
        (div_le_self hB0.le ha) (zero_le_one.trans hc))⟩
    have hCS : (H.card:ℝ)*|E|^2 ≤ occ.ncard*total :=
      twoPrimeDifference K n P f H F ⟨0,h0⟩ (fun u hu i ↦ (htrans u hu i).1)
    have hT : q ≤ U*B := ((le_mul_of_one_le_right hq.le hL).trans hPL).trans
      (mul_le_mul_of_nonneg_right hU hB0.le)
    let X := {x : Vec (𝓞 K) n | eval x F ∈ P ∧ ∀ i, integralWidth (x i:K) (U*B)}
    have hX : CardBound X ((MvPolynomial.map (Ideal.Quotient.mk P) F).totalDegree *
        (3^d*(U*B))^n/q) := polynomialCongruenceBox_card P hP F hF hT
    have hsub : occ ⊆ X := by
      rintro x ⟨hx, u, hu, hxu⟩
      refine ⟨hx, fun i ↦ ?_⟩
      let T := max M c*B
      have widen {z : K} {a : ℝ} (h : integralWidth z (a*B)) (ha : a ≤ max M c) : integralWidth z T :=
        ⟨h.1, fun v ↦ (h.2 v).trans (mul_le_mul_of_nonneg_right ha hB0.le)⟩
      have hw := width_sub (x := (x+u) i) (y := u i)
        (widen (hf (x+u) hxu i) (le_max_left ..)) (widen (htrans u hu i).2 (le_max_right ..))
      have hd : (x+u) i-u i = x i := add_sub_cancel_right ..
      rw [hd] at hw
      refine ⟨hw.1, fun v ↦ (hw.2 v).trans ?_⟩
      dsimp only [T, U]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hB0.le
    have hocc : (occ.ncard:ℝ) ≤ k*B^n/q := calc
      _ ≤ (X.ncard:ℝ) := by exact_mod_cast Set.ncard_le_ncard hsub hX.1
      _ ≤ (MvPolynomial.map (Ideal.Quotient.mk P) F).totalDegree*(3^d*(U*B))^n/q := hX.2
      _ ≤ 3*(3^d*(U*B))^n/q := by gcongr; exact_mod_cast hdeg
      _ = _ := by dsimp only [k]; rw [← mul_assoc ((3:ℝ)^d) U B, mul_pow]; ring
    have hpos : 0 ≤ total := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
    change |E|^2 ≤ C*B^n/(q*L^n)*total
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hq (pow_pos hL0 _))]
    calc
      _ ≤ |E|^2*(q*((2*a)^n*H.card)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlen hq.le) (sq_nonneg _)
      _ = ((2*a)^n*q)*(H.card*|E|^2) := by ring
      _ ≤ ((2*a)^n*q)*((k*B^n/q)*total) := mul_le_mul_of_nonneg_left
        (hCS.trans (mul_le_mul_of_nonneg_right hocc hpos)) (by positivity)
      _ = ((2*a)^n*k)*B^n*total := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg hB0.le _)) hpos

/-- The original difference inequality with an enlarged shift box. -/
theorem arithmeticTwoPrimeDifference : Claim.arithmeticTwoPrimeDifference := by
  intro K _ _ n b M hm
  obtain ⟨c,hc,choose⟩ := arithmeticTwoPrimeDifference_withRadius K n b M hm
  obtain ⟨C,hC,estimate⟩ := choose 1 le_rfl
  refine ⟨C,hc.trans hC,?_⟩
  intro P _ hp B L hb hl scale
  obtain ⟨H,zero,size,width,bound⟩ := estimate P hp B L hb hl scale
  refine ⟨H,zero,by simpa using size,?_,bound⟩
  intro h hh i
  obtain ⟨mem,w⟩ := width h hh i
  exact ⟨mem,w.1,fun v ↦ (w.2 v).trans (by simpa using mul_le_mul_of_nonneg_right hC (zero_le_one.trans hb))⟩

end DimensionGrowth
