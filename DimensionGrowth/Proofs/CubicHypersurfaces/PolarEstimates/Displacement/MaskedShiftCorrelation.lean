/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftProperCorrelation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Absolute counts for the physical correlation in the two-prime
inequality, with independently masked endpoints. -/

@[expose] public noncomputable section
open MvPolynomial NumberField Module Filter
open scoped Classical
namespace DimensionGrowth

/-- The real centered congruence indicator before multiplication by the
archimedean cutoff and endpoint mask. -/
def integralCentered {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (J : Ideal (𝓞 K)) (x : Vec (𝓞 K) n) : ℝ :=
  (if eval x F∈J then 1 else 0) - (J.absNorm:ℝ)⁻¹

/-- With the same endpoints this is the real finite sum used by DIFF. -/
def finiteShiftPair {α : Type*} [Add α] (u v : α →₀ ℝ) (h : α) : ℝ :=
  ∑ x ∈ v.support, u (x+h)*v x

/-- A cutoff bounded in absolute value by M and any real unit-interval
mask satisfy the pointwise bound at either endpoint. -/
theorem integralCentered_mask_bound {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (J : Ideal (𝓞 K)) (w mask : Vec (𝓞 K) n → ℝ)
    {M : ℝ} (bound : ∀ x, |w x| ≤ M) (unit : ∀ x, 0≤mask x ∧ mask x≤1)
    (x : Vec (𝓞 K) n) : |w x*(mask x*integralCentered F J x)| ≤ M*|integralCentered F J x| := by
  rw [abs_mul,abs_mul,abs_of_nonneg (unit x).1,←mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) (unit x).2).trans (bound x)) (abs_nonneg _)

private theorem finiteShiftPair_expand {α : Type*} [Add α] (u v : α →₀ ℝ) (h : α)
    (S : Finset α) (sub : v.support ⊆ S) : finiteShiftPair u v h = ∑ x ∈ S, u (x+h)*v x := by
  apply Finset.sum_subset sub
  exact fun x _ out ↦ by rw [Finsupp.notMem_support_iff.mp out,mul_zero]

/-- The four terms retain one reciprocal norm per centering factor.
No comparison between two signed correlations is needed. -/
theorem finiteShiftPair_fourCounts {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (J : Ideal (𝓞 K)) (u v : Vec (𝓞 K) n →₀ ℝ) (h : Vec (𝓞 K) n)
    (S : Finset (Vec (𝓞 K) n)) (sub : v.support ⊆ S) {M : ℝ} (hm : 0≤M)
    (hu : ∀ x, |u x| ≤ M*|integralCentered F J x|) (hv : ∀ x, |v x| ≤ M*|integralCentered F J x|) :
    let a := (J.absNorm:ℝ)⁻¹
    |finiteShiftPair u v h| ≤ M^2*(((S.filter (fun x ↦ eval x F∈J ∧ eval (x+h) F∈J)).card:ℝ)
      +a*(S.filter (fun x ↦ eval x F∈J)).card+a*(S.filter (fun x ↦ eval (x+h) F∈J)).card+a^2*S.card) := by
  intro a
  let b (x : Vec (𝓞 K) n) : ℝ := if eval x F∈J then 1 else 0
  have pa : 0≤a := inv_nonneg.mpr (Nat.cast_nonneg _)
  have env (x : Vec (𝓞 K) n) : |integralCentered F J x| ≤ b x+a := by
    have nb : 0≤b x := by dsimp only [b]; split <;> norm_num
    change |b x-a|≤b x+a
    simpa only [abs_of_nonneg pa,abs_of_nonneg nb] using abs_sub (b x) a
  have each (x : Vec (𝓞 K) n) : |u (x+h)*v x| ≤ M^2*((if eval x F∈J ∧ eval (x+h) F∈J then (1:ℝ) else 0)
      +a*b x+a*b (x+h)+a^2) := by
    rw [abs_mul]
    calc _ ≤ (M*(b (x+h)+a))*(M*(b x+a)) :=
           mul_le_mul ((hu _).trans (mul_le_mul_of_nonneg_left (env _) hm))
             ((hv _).trans (mul_le_mul_of_nonneg_left (env _) hm)) (abs_nonneg _)
             (mul_nonneg hm ((abs_nonneg _).trans (env _)))
         _ = _ := by by_cases e : eval x F∈J <;> by_cases s : eval (x+h) F∈J <;> simp [b,e,s] <;> ring
  rw [finiteShiftPair_expand u v h S sub]
  apply (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun x _ ↦ each x).trans_eq ?_)
  rw [←Finset.mul_sum]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,b,Finset.sum_boole,Finset.sum_const,nsmul_eq_mul]
  ring

/-- The absolute diagonal is controlled by the unweighted congruence
count in any box covering the cutoff, and by the squared centering term. -/
theorem finiteShiftPair_diagonal_counts {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (J : Ideal (𝓞 K)) (u v : Vec (𝓞 K) n →₀ ℝ)
    (S : Finset (Vec (𝓞 K) n)) (sub : v.support ⊆ S) {M : ℝ} (hm : 0≤M)
    (hu : ∀ x, |u x| ≤ M*|integralCentered F J x|) (hv : ∀ x, |v x| ≤ M*|integralCentered F J x|) :
    |finiteShiftPair u v 0| ≤ M^2*(((S.filter (fun x ↦ eval x F∈J)).card:ℝ)
      +S.card*((J.absNorm:ℝ)⁻¹)^2) := by
  let a := (J.absNorm:ℝ)⁻¹
  have pa : 0≤a := inv_nonneg.mpr (Nat.cast_nonneg _)
  have each (x) : |u (x+0)*v x| ≤ M^2*((if eval x F∈J then (1:ℝ) else 0)+a^2) := by
    rw [add_zero,abs_mul]
    calc _ ≤ (M*|integralCentered F J x|)^2 := by
           rw [pow_two]; exact mul_le_mul (hu _) (hv _) (abs_nonneg _) (mul_nonneg hm (abs_nonneg _))
         _ ≤ _ := by
           rw [mul_pow,sq_abs]
           apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
           change ((if eval x F∈J then (1:ℝ) else 0)-a)^2 ≤ _
           split <;> ring_nf <;> linarith
  rw [finiteShiftPair_expand u v 0 S sub]
  apply (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun x _ ↦ each x).trans_eq ?_)
  rw [←Finset.mul_sum,Finset.sum_add_distrib]
  simp [a]

/-- The simultaneous and single congruence counts on a finite grid
covering any fixed dilation of the original box. -/
theorem shiftedCongruence_fourCounts (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 2≤n)
    (W : ℝ) (w1 : 1≤W) : ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀,
      ∀ (J : Ideal (𝓞 K)) (dyad : J∈primeDyad K (B^(6/5:ℝ))),
      letI : J.IsMaximal := dyad.2.1.isMaximal dyad.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n) (h : Vec (𝓞 K) n), geoForm 3 (map (Ideal.Quotient.mk J) F) →
        map (Ideal.Quotient.mk J) (shiftIntegralPolar F h) ≠ 0 →
        ∃ S : Finset (Vec (𝓞 K) n), (∀ x, (fun i ↦ (x i:K)) ∈ integralBox K n (W*B) → x∈S) ∧
          let a := (J.absNorm:ℝ)⁻¹
          ((S.filter (fun x ↦ eval x F∈J ∧ eval (x+h) F∈J)).card:ℝ) +
            a*(S.filter (fun x ↦ eval x F∈J)).card + a*(S.filter (fun x ↦ eval (x+h) F∈J)).card +
            a^2*S.card ≤ C*B^((n:ℝ)-2) := by
  let r := finrank ℚ K
  let D := (3:ℝ)^r*W
  have d1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) w1
  obtain ⟨c,c1,grid⟩ := shiftCubic_grid n hn
  let U := c*D^n
  obtain ⟨B₀,large⟩ := eventually_atTop.mp (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).eventually_gt_atTop
    ((2:ℝ)^r*W)).and (eventually_ge_atTop (1:ℝ)))
  refine ⟨4*U,by dsimp [U]; positivity,B₀,?_⟩
  intro B high J dyad
  let : J.IsMaximal := dyad.2.1.isMaximal dyad.1
  let := Ideal.Quotient.field J
  intro F h geo nonvertex
  obtain ⟨room,bo⟩ := large B high
  have bp := zero_lt_one.trans_le bo
  have wb := one_le_mul_of_one_le_of_one_le w1 bo
  have diam : (2:ℝ)^r*(W*B) < J.absNorm := calc
    _ = ((2:ℝ)^r*W)*B := by ring
    _ < B^(1/5:ℝ)*B := mul_lt_mul_of_pos_right room bp
    _ = B^(6/5:ℝ) := by rw [← Real.rpow_add_one bp.ne']; norm_num
    _ ≤ _ := dyad.2.2.1
  have side : CardBound {x : 𝓞 K | integralWidth (x:K) (W*B)} (D*B) := by
    simpa [D,r,max_eq_right wb,← mul_assoc] using
      idealCosetWidth_card (⊤ : Ideal (𝓞 K)) top_ne_bot 0 (W*B) (zero_le_one.trans wb)
  let T := side.1.toFinset
  let S := Fintype.piFinset (fun _ : Fin n ↦ T)
  let L := max 1 T.card
  have tc : (T.card:ℝ) ≤ D*B := by simpa only [T,← Set.ncard_eq_toFinset_card] using side.2
  have lc : (L:ℝ) ≤ D*B := by
    dsimp only [L]; rw [Nat.cast_max,Nat.cast_one]
    exact max_le (one_le_mul_of_one_le_of_one_le d1 bo) tc
  let k := 𝓞 K ⧸ J
  let red := Ideal.Quotient.mk J
  let ι := algebraMap k (Alg k)
  let ρ : 𝓞 K →+* Alg k := ι.comp red
  let z (x : Vec (𝓞 K) n) := ρ ∘ x
  let f := geometric (map red F)
  let G : Fin n → Finset (Alg k) := fun _ ↦ T.image ρ
  have inj : Set.InjOn z S := by
    intro x hx y hy eq
    funext i
    apply reduction_injective_on_coset (⊤ : Ideal (𝓞 K)) J 0 (zero_le_one.trans wb)
      (Ideal.isCoprime_iff_sup_eq.mpr (by simp)) (by simpa using diam)
    · exact ⟨Submodule.mem_top,side.1.mem_toFinset.mp (Fintype.mem_piFinset.mp hx i)⟩
    · exact ⟨Submodule.mem_top,side.1.mem_toFinset.mp (Fintype.mem_piFinset.mp hy i)⟩
    · exact ι.injective (congrFun eq i)
  have inGrid (x) (hx : x ∈ S) : z x ∈ gridSet G := fun i ↦ Finset.mem_image_of_mem ρ (Fintype.mem_piFinset.mp hx i)
  have polarNz : polar f (z h) ≠ 0 := by
    have nz := (map_ne_zero_iff _ (MvPolynomial.map_injective ι ι.injective)).mpr nonvertex
    rw [shiftIntegralPolar_map red,shiftIntegralPolar_map ι] at nz
    simpa only [f,geometric,z,ρ,shiftIntegralPolar,polar,smul_eq_C_mul,Function.comp_def,RingHom.comp_apply] using nz
  obtain ⟨both,first,second⟩ := grid (Alg k) f (z h) (geo.1.map ι) geo.2 polarNz G L
    (le_max_left ..) (fun _ ↦ Finset.card_image_le.trans (le_max_right ..))
  have ev (x : Vec (𝓞 K) n) : eval x F ∈ J ↔ eval (z x) f=0 := by
    have val : ι (red (eval x F)) = eval (z x) f :=
      (congrArg ι (MvPolynomial.map_eval red x F)).trans (MvPolynomial.map_eval ι (red ∘ x) (map red F))
    rw [← val,map_eq_zero_iff _ ι.injective]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  have valAdd (x) : z (x+h) = z x+z h := funext fun i ↦ ρ.map_add (x i) (h i)
  have shifted (x) (mem : eval (x+h) F ∈ J) : eval (z x+z h) f=0 := by
    rw [← valAdd]
    exact (ev (x+h)).mp mem
  have take (P : Vec (𝓞 K) n → Prop) (Y : Set (Vec (Alg k) n)) (e : ℕ) (le : e ≤ n)
      (maps : ∀ x, P x → z x ∈ Y) (size : CardBound (Y ∩ gridSet G) (c*(L:ℝ)^e)) :
      ((S.filter P).card:ℝ) ≤ U*B^e := by
    have mem : Set.MapsTo z ((S.filter P : Finset _) : Set _) (Y ∩ gridSet G) := fun x hx ↦
      ⟨maps x (Finset.mem_filter.mp hx).2,inGrid x (Finset.mem_filter.mp hx).1⟩
    have count := Set.ncard_le_ncard_of_injOn z mem (inj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)) size.1
    rw [Set.ncard_coe_finset] at count
    apply ((Nat.cast_le (α := ℝ)).mpr count).trans (size.2.trans ?_)
    calc c*(L:ℝ)^e ≤ c*(D*B)^e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lc e) (zero_le_one.trans c1)
         _ = (c*D^e)*B^e := by rw [mul_pow]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d1 le)
           (zero_le_one.trans c1)) (by positivity)
  have cover (x) (hx : (fun i ↦ (x i:K)) ∈ integralBox K n (W*B)) : x ∈ S :=
    Fintype.mem_piFinset.mpr fun i ↦ side.1.mem_toFinset.mpr ⟨hx.1 i,hx.2 i⟩
  have joint := take (fun x ↦ eval x F ∈ J ∧ eval (x+h) F ∈ J) {y | eval y f=0 ∧ eval (y+z h) f=0}
    (n-2) (Nat.sub_le ..) (fun x ⟨one,two⟩ ↦ ⟨(ev x).mp one,shifted x two⟩) both
  have left := take (fun x ↦ eval x F ∈ J) _ _ (Nat.sub_le ..) (fun x mem ↦ (ev x).mp mem) first
  have right := take (fun x ↦ eval (x+h) F ∈ J) _ _ (Nat.sub_le ..) shifted second
  have card : (S.card:ℝ) ≤ U*B^n := calc
    _ = (T.card:ℝ)^n := by simp [S,Fintype.card_piFinset]
    _ ≤ (D*B)^n := pow_le_pow_left₀ (by positivity) tc _
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) c1) (by positivity)
  let a := (J.absNorm:ℝ)⁻¹
  have bl : B ≤ (J.absNorm:ℝ) :=
    ((Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (1:ℝ) ≤ 6/5))).trans dyad.2.2.1
  have pa : 0 ≤ a := inv_nonneg.mpr (Nat.cast_nonneg _)
  have ab : a ≤ B⁻¹ := inv_le_inv₀ (bp.trans_le bl) bp |>.mpr bl
  have b1 : B^(n-1) = B^(n-2)*B := by rw [← pow_succ]; congr 1; omega
  have b2 : B^n = B^(n-2)*B^2 := by rw [← pow_add]; congr 1; omega
  have single (x : ℝ) (px : 0 ≤ x) (bound : x ≤ U*B^(n-1)) : a*x ≤ U*B^(n-2) := calc
    _ ≤ B⁻¹*(U*B^(n-1)) := mul_le_mul ab bound px (inv_nonneg.mpr bp.le)
    _ = _ := by rw [b1]; field_simp
  have last : a^2*(S.card:ℝ) ≤ U*B^(n-2) := calc
    _ ≤ (B⁻¹)^2*(U*B^n) := mul_le_mul (pow_le_pow_left₀ pa ab 2) card (by positivity) (sq_nonneg _)
    _ = _ := by rw [b2]; field_simp
  have dim : (n:ℝ)-2 = ((n-2:ℕ):ℝ) := by rw [Nat.cast_sub hn]; norm_num
  rw [dim,Real.rpow_natCast]
  refine ⟨S,cover,?_⟩
  change _+a*_+a*_+a^2*(S.card:ℝ) ≤ _
  let R := U*B^(n-2)
  rw [show 4*U*B^(n-2) = R+R+R+R by dsimp only [R]; ring]
  convert! add_le_add (add_le_add (add_le_add joint (single _ (Nat.cast_nonneg _) left))
    (single _ (Nat.cast_nonneg _) right)) last using 1
  congr

/-- Uniform nonvertex cost for independently weighted and masked
endpoints in the finite correlation used by Cauchy--Schwarz. -/
theorem maskedShiftPair_nonvertex (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 2≤n)
    (W M : ℝ) (w1 : 1≤W) (mp : 0<M) : ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀,
      ∀ (J : Ideal (𝓞 K)) (dyad : J∈primeDyad K (B^(6/5:ℝ))),
      letI : J.IsMaximal := dyad.2.1.isMaximal dyad.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n) (h : Vec (𝓞 K) n), geoForm 3 (map (Ideal.Quotient.mk J) F) →
        map (Ideal.Quotient.mk J) (shiftIntegralPolar F h) ≠ 0 →
        ∀ u v : Vec (𝓞 K) n →₀ ℝ, (∀ x ∈ v.support, (fun i ↦ (x i:K))∈integralBox K n (W*B)) →
          (∀ x, |u x|≤M*|integralCentered F J x|) → (∀ x, |v x|≤M*|integralCentered F J x|) →
          |finiteShiftPair u v h| ≤ C*B^((n:ℝ)-2) := by
  obtain ⟨c,cp,B₀,counts⟩ := shiftedCongruence_fourCounts K n hn W w1
  refine ⟨M^2*c,by positivity,B₀,?_⟩
  intro B high J dyad
  let : J.IsMaximal := dyad.2.1.isMaximal dyad.1
  let := Ideal.Quotient.field J
  intro F h geo nv u v support hu hv
  obtain ⟨S,cover,bound⟩ := counts B high J dyad F h geo nv
  exact (finiteShiftPair_fourCounts F J u v h S (fun x hx ↦ cover x (support x hx)) mp.le hu hv).trans
    ((mul_le_mul_of_nonneg_left bound (sq_nonneg M)).trans_eq (mul_assoc ..).symm)

end DimensionGrowth
