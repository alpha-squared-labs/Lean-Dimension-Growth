/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionArchimedean
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldSectionHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! The norm sublevel estimate for a univariate polynomial along the first column in the
short-section counts for cubic fivefolds and sixfolds. The product formula bounds the number of
dyadic windows at all places, including for integral values close to zero at only some embeddings. -/

public noncomputable section
open Module NumberField Polynomial
namespace DimensionGrowth

private theorem dyadicProductWindows (ι : Type*) [Fintype ι] [Nonempty ι] {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W → ∃ (m : ℕ) (V : Fin m → ι → ℝ),
      (m:ℝ) ≤ C*W^η ∧ (∀ i v, 0 < V i v) ∧
      ∀ u : ι → ℝ, (∀ v, 0 ≤ u v ∧ u v ≤ W) → 1 ≤ ∏ v, u v →
        ∃ i, ∀ v, u v ≤ V i v ∧ V i v ≤ 2*u v := by
  classical
  let s := Fintype.card ι
  have hs : 0 < (s:ℝ) := by exact_mod_cast Fintype.card_pos
  let θ := η/((s+1:ℕ)*s)
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  let c := 1/(θ*Real.log 2)+1
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨c^s, pow_pos hc _, ?_⟩
  intro W hW
  have pW := zero_lt_one.trans_le hW
  let H := W^(s+1)
  let M := W^s
  have pM : 0 < M := pow_pos pW _
  have hH : 1 ≤ H := one_le_pow₀ hW
  obtain ⟨l,low,high⟩ := exists_nat_pow_near hH (by norm_num : (1:ℝ) < 2)
  let E := ι → Fin (l+1)
  let equiv := Fintype.equivFin E
  let V (e : E) (v : ι) : ℝ := 2*(2:ℝ)^(e v).val/M
  refine ⟨_, fun i ↦ V (equiv.symm i), ?_, fun _ _ ↦ div_pos (by positivity) pM, ?_⟩
  · have levels := dyadicLevels_bound hH hθ low
    have exponent : ((s+1:ℕ):ℝ)*(θ*s) = η := by
      dsimp only [θ]
      push_cast
      field_simp
    change (Fintype.card (ι → Fin (l+1)):ℝ) ≤ _
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add_one]
    calc
      _ ≤ (c*H^θ)^s := pow_le_pow_left₀ (by positivity) levels s
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast (zero_le_one.trans hH), ← Real.rpow_natCast_mul pW.le,
          exponent]
  · intro u bounds total
    have scale (v : ι) : 1 ≤ M*u v ∧ M*u v ≤ H := by
      have rest : ∏ w ∈ Finset.univ.erase v, u w ≤ M := calc
        _ ≤ ∏ _w ∈ Finset.univ.erase v, W := Finset.prod_le_prod₀ (fun w _ ↦ (bounds w).1) (fun w _ ↦ (bounds w).2)
        _ ≤ ∏ _w : ι, W := Finset.prod_le_prod_of_subset_of_one_le₀
          (Finset.erase_subset ..) (fun _ _ ↦ pW.le) (fun _ _ _ ↦ hW)
        _ = M := by simp [M, s]
      exact ⟨total.trans ((Finset.prod_erase_mul _ _ (Finset.mem_univ v)).symm.trans_le
        (mul_le_mul_of_nonneg_right rest (bounds v).1)), (mul_le_mul_of_nonneg_left (bounds v).2 pM.le).trans_eq
        (pow_succ W s).symm⟩
    choose j jl jh using fun v ↦ exists_nat_pow_near (scale v).1 (by norm_num : (1:ℝ) < 2)
    have jl' (v : ι) : j v < l+1 := by
      by_contra! ge
      exact high.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ge).trans ((jl v).trans (scale v).2))
    let e : E := fun v ↦ ⟨j v,jl' v⟩
    refine ⟨equiv e, fun v ↦ ?_⟩
    change u v ≤ V (equiv.symm (equiv e)) v ∧ V (equiv.symm (equiv e)) v ≤ 2*u v
    rw [Equiv.symm_apply_apply]
    change u v ≤ 2*2^(j v)/M ∧ 2*2^(j v)/M ≤ 2*u v
    rw [le_div_iff₀ pM, div_le_iff₀ pM]
    constructor
    · simpa only [pow_succ', mul_comm (u v) M] using (jh v).le
    · linarith [mul_le_mul_of_nonneg_left (jl v) (by norm_num : (0:ℝ) ≤ 2),
        mul_comm M (u v)]

@[expose] def polynomialNormSublevel {K : Type} [Field K] [NumberField K]
    (g : Polynomial K) (W T : ℝ) : Set (𝓞 K) :=
  {x | let y := g.eval (x:K)
    1 ≤ (|Algebra.norm ℚ y| : ℝ) ∧ (|Algebra.norm ℚ y| : ℝ) ≤ T ∧
    ∀ v : InfinitePlace K, (v y)^v.mult ≤ W}

/-- If the weighted absolute values of g(x) are ≤ W at all infinite
places and 1 ≤ |N g(x)| ≤ T, the count is
O(K,d,η)(W^η max(1,(T/|N lc(g)|)^(1/d))). Includes all x in O_K,
with the constant fixed before the coefficients and both cutoffs. -/
theorem polynomialNormSublevel_count (K : Type) [Field K] [NumberField K] (d : ℕ)
    (hd : 0 < d) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Polynomial K) (W T : ℝ), g.natDegree = d → 1 ≤ W → 0 ≤ T →
      CardBound (polynomialNormSublevel g W T)
        (C*W^η*max 1 ((T/(|Algebra.norm ℚ g.leadingCoeff|:ℝ))^((d:ℝ)⁻¹))) := by
  classical
  let s := Fintype.card (InfinitePlace K)
  let r := finrank ℚ K
  obtain ⟨c, hc, cover⟩ := dyadicProductWindows (InfinitePlace K) hη
  let k := (2:ℝ)^r
  let a := (2:ℝ)^s
  let e := (d:ℝ)⁻¹
  have pe : 0 < e := by dsimp only [e]; positivity
  have hk : 1 ≤ k := one_le_pow₀ (by norm_num)
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  let L := k*a^e
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hk (Real.one_le_rpow ha pe.le)
  let C := c*d^s*k*L
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro g W T dg hW hT
  obtain ⟨m,V,num,Vpos,bins⟩ := cover W hW
  let lead := g.leadingCoeff
  have nl : lead ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun eq ↦ by simp [eq] at dg; omega)
  have localPos (v : InfinitePlace K) : 0 < v lead := v.pos_iff.mpr nl
  let N : ℝ := ∏ v : InfinitePlace K, (v lead)^v.mult
  have pN : 0 < N := Finset.prod_pos (fun v _ ↦ pow_pos (localPos v) _)
  have normN : N = (|Algebra.norm ℚ g.leadingCoeff|:ℝ) := by
    simpa only [Rat.cast_abs] using InfinitePlace.prod_eq_abs_norm lead
  let P := max 1 ((T/N)^e)
  have hP : 1 ≤ P := le_max_left ..
  let E := {i : Fin m // (∏ v, V i v) ≤ a*T}
  let cap (i : E) (v : InfinitePlace K) := (V i.val v)^((v.mult:ℝ)⁻¹)
  let rad (i : E) (v : InfinitePlace K) := (cap i v / v lead)^e
  have pos (i : E) (v : InfinitePlace K) : 0 < cap i v := Real.rpow_pos_of_pos (Vpos ..) _
  have vol (i : E) : (∏ v, (rad i v)^v.mult) ≤ a^e*(T/N)^e := by
    have binVol (v : InfinitePlace K) : (rad i v)^v.mult = ((V i.val v)/(v lead)^v.mult)^e := by
      rw [show (V i.val v) = (cap i v)^v.mult from
        (Real.rpow_inv_natCast_pow (Vpos ..).le InfinitePlace.mult_ne_zero).symm, ← div_pow]
      dsimp only [rad]
      rw [← Real.rpow_mul_natCast (div_pos (pos i v) (localPos v)).le,
        ← Real.rpow_natCast_mul (div_pos (pos i v) (localPos v)).le, mul_comm e]
    simp_rw [binVol]
    rw [Real.finsetProd_rpow _ _ (fun v _ ↦ div_nonneg (Vpos ..).le (pow_nonneg (localPos v).le _)),
      Finset.prod_div_distrib, ← Real.mul_rpow (zero_le_one.trans ha) (div_nonneg hT pN.le)]
    apply Real.rpow_le_rpow (div_nonneg (Finset.prod_nonneg (fun _ _ ↦ (Vpos ..).le)) pN.le) _ pe.le
    exact (div_le_div_of_nonneg_right i.property pN.le).trans_eq (mul_div_assoc ..)
  let S := polynomialNormSublevel g W T
  let cell (i : E) := {x : 𝓞 K | ∀ v : InfinitePlace K, v (g.eval (x:K)) ≤ v lead * (rad i v)^d}
  have enters (x : 𝓞 K) (hx : x ∈ S) : ∃ i : E, x ∈ cell i := by
    let y := g.eval (x:K)
    let u (v : InfinitePlace K) := (v y)^v.mult
    have eq : (∏ v, u v) = (|Algebra.norm ℚ y|:ℝ) := by
      simpa only [Rat.cast_abs] using InfinitePlace.prod_eq_abs_norm y
    obtain ⟨j,bound⟩ := bins u (fun v ↦ ⟨pow_nonneg (apply_nonneg ..) _,hx.2.2 v⟩) (hx.1.trans_eq eq.symm)
    have kept : (∏ v, V j v) ≤ a*T := calc
      _ ≤ ∏ v, 2*u v := Finset.prod_le_prod₀ (fun _ _ ↦ (Vpos ..).le) (fun v _ ↦ (bound v).2)
      _ = a*(∏ v, u v) := by simp [Finset.prod_mul_distrib, a, s]
      _ ≤ _ := mul_le_mul_of_nonneg_left (eq.trans_le hx.2.1) (zero_le_one.trans ha)
    let i : E := ⟨j,kept⟩
    refine ⟨i,fun v ↦ ?_⟩
    have localSize : v y ≤ cap i v := le_of_pow_le_pow_left₀ InfinitePlace.mult_ne_zero (pos i v).le
      ((bound v).1.trans_eq (Real.rpow_inv_natCast_pow (Vpos j v).le InfinitePlace.mult_ne_zero).symm)
    change v y ≤ v lead * ((cap i v/v lead)^e)^d
    rw [show ((cap i v/v lead)^e)^d = cap i v/v lead from
      Real.rpow_inv_natCast_pow (div_pos (pos i v) (localPos v)).le hd.ne', mul_div_cancel₀ _ (localPos v).ne']
    exact localSize
  have each (i : E) : CardBound (cell i) ((d:ℝ)^s * (k*(L*P))) := by
    have count := polynomialEmbeddingWindow_count K g (dg ▸ hd) (rad i)
      (fun v ↦ (Real.rpow_pos_of_pos (div_pos (pos i v) (localPos v)) _).le)
    rw [dg] at count
    refine count.weaken (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (max_le (one_le_mul_of_one_le_of_one_le hL hP) ?_) (zero_le_one.trans hk)) (by positivity))
    calc
      k*(∏ v, (rad i v)^v.mult) ≤ k*(a^e*(T/N)^e) := mul_le_mul_of_nonneg_left (vol i) (zero_le_one.trans hk)
      _ ≤ L*P := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (le_max_right ..) (zero_le_one.trans hL)
  have total := cardBound_of_finite_cover S cell enters each
  have ne : (Fintype.card E : ℝ) ≤ c*W^η :=
    (Nat.cast_le.mpr ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin m))).trans num
  apply total.weaken
  calc
    _ ≤ (c*W^η)*((d:ℝ)^s*(k*(L*P))) := mul_le_mul_of_nonneg_right ne (by positivity)
    _ = _ := by dsimp only [P, C]; rw [normN]; ring

/-- The weighted first-coordinate sum for 0 < α < 1/d. When
V is comparable to |N(lc(g))| J^d, the second term is O(J V^(-α)).
The two small powers pay only for the archimedean windows and norm bins. -/
theorem polynomialNorm_negativeMoment (K : Type) [Field K] [NumberField K]
    (d : ℕ) (hd : 0 < d) (α η : ℝ) (hα : 0 < α) (small : α < (d:ℝ)⁻¹) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Polynomial K) (W V : ℝ), g.natDegree = d → 1 ≤ W → 1 ≤ V →
      (∑ᶠ x ∈ polynomialNormSublevel g W V, (|Algebra.norm ℚ (g.eval (x:K))|:ℝ)^(-α)) ≤
        C*W^η*V^η*(1+2^((d:ℝ)⁻¹)*V^((d:ℝ)⁻¹-α)/(|Algebra.norm ℚ g.leadingCoeff|:ℝ)^((d:ℝ)⁻¹)) := by
  classical
  obtain ⟨c,hc,count⟩ := polynomialNormSublevel_count K d hd η hη
  let k := 1/(η*Real.log 2)+1
  have hk : 0 < k := by dsimp only [k]; positivity
  refine ⟨c*k,mul_pos hc hk,?_⟩
  intro g W V dg hW hV
  let e := (d:ℝ)⁻¹
  let N : ℝ := |(Algebra.norm ℚ g.leadingCoeff : ℝ)|
  have lead : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun eq ↦ by simp [eq] at dg; omega)
  have pN : 0 < N := abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr lead))
  let val (x : 𝓞 K) : ℝ := |(Algebra.norm ℚ (g.eval (x:K)) : ℝ)|
  let G := 1+2^e*V^(e-α)/N^e
  have posG : 0 ≤ 2^e*V^(e-α)/N^e := by positivity
  let finite := (count g W V dg hW (zero_le_one.trans hV)).1
  let S := finite.toFinset
  obtain ⟨m,lo,hi⟩ := exists_nat_pow_near hV (by norm_num : (1:ℝ) < 2)
  choose j low high using fun x : 𝓞 K ↦ exists_nat_pow_near (le_max_left 1 (val x)) (by norm_num : (1:ℝ) < 2)
  have index (x : 𝓞 K) (hx : x ∈ S) : j x ∈ Finset.range (m+1) := by
    have member := finite.mem_toFinset.mp hx
    apply Finset.mem_range.mpr
    by_contra! ge
    exact hi.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ge).trans
      ((low x).trans (max_le hV member.2.1)))
  let T (i : ℕ) := S.filter (fun x ↦ j x = i)
  have per (i : ℕ) (mem : i ∈ Finset.range (m+1)) :
      ∑ x ∈ T i, (val x)^(-α) ≤ c*W^η*G := by
    let X := (2:ℝ)^i
    have hX : 1 ≤ X := one_le_pow₀ (by norm_num)
    have pX := zero_lt_one.trans_le hX
    have cap : X ≤ V := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.le_of_lt_succ (Finset.mem_range.mp mem))).trans lo
    have bin (x : 𝓞 K) (hx : x ∈ T i) : x ∈ polynomialNormSublevel g W V ∧ X ≤ val x ∧ val x ≤ 2*X := by
      obtain ⟨hx, idx⟩ := Finset.mem_filter.mp hx
      have fits := finite.mem_toFinset.mp hx
      refine ⟨fits, ?_, ?_⟩
      · simpa only [X, idx, max_eq_right (show 1 ≤ val x from fits.1)] using low x
      · simpa only [X, idx, max_eq_right (show 1 ≤ val x from fits.1), pow_succ'] using (high x).le
    have sub : (↑(T i) : Set _) ⊆ polynomialNormSublevel g W (2*X) := fun x hx ↦
      ⟨(bin x hx).1.1, (bin x hx).2.2, (bin x hx).1.2.2⟩
    have num := count g W (2*X) dg hW (by positivity)
    have size : ((T i).card : ℝ) ≤ c*W^η*max 1 ((2*X/N)^e) :=
      (Nat.cast_le.mpr (by simpa using Set.ncard_le_ncard sub num.1 : (T i).card ≤ _)).trans num.2
    have budget : max 1 ((2*X/N)^e)*X^(-α) ≤ G := by
      by_cases sm : (2*X/N)^e ≤ 1
      · rw [max_eq_left sm, one_mul]
        exact (Real.rpow_le_one_of_one_le_of_nonpos hX (neg_nonpos.mpr hα.le)).trans (le_add_of_nonneg_right posG)
      · rw [max_eq_right (le_of_not_ge sm)]
        calc
          _ = 2^e*X^(e-α)/N^e := by
            rw [Real.div_rpow (by positivity) pN.le, Real.mul_rpow (by norm_num) pX.le,
              Real.rpow_sub pX, Real.rpow_neg pX.le]
            ring
          _ ≤ 2^e*V^(e-α)/N^e := by
            apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg pN.le _)
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pX.le cap (sub_nonneg.mpr small.le)) (by positivity)
          _ ≤ G := le_add_of_nonneg_left zero_le_one
    calc
      _ ≤ ∑ _x ∈ T i, X^(-α) := Finset.sum_le_sum (fun x hx ↦
        Real.rpow_le_rpow_of_nonpos pX (bin x hx).2.1 (neg_nonpos.mpr hα.le))
      _ = ((T i).card:ℝ)*X^(-α) := by simp
      _ ≤ c*W^η*max 1 ((2*X/N)^e)*X^(-α) := mul_le_mul_of_nonneg_right size (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left budget (by positivity)
  rw [finsum_mem_eq_finite_toFinset_sum _ finite]
  change ∑ x ∈ S, (val x)^(-α) ≤ _
  calc
    _ = ∑ i ∈ Finset.range (m+1), ∑ x ∈ T i, (val x)^(-α) := (Finset.sum_fiberwise_of_maps_to index _).symm
    _ ≤ ∑ _i ∈ Finset.range (m+1), c*W^η*G := Finset.sum_le_sum per
    _ = ((m:ℝ)+1)*(c*W^η*G) := by simp
    _ ≤ (k*V^η)*(c*W^η*G) := mul_le_mul_of_nonneg_right (dyadicLevels_bound hV hη lo) (by dsimp only [G]; positivity)
    _ = _ := by dsimp only [G,N,e]; ring

end DimensionGrowth
