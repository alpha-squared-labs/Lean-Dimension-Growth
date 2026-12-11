/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftProperIntersection
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftVertexReduction
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ShiftDiagonalBox
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The nonzero-shift correlation on the original number-field box.
Each single congruence is kept with its 1/NJ factor, and the constant
term with its 1/(NJ)² factor. -/

public noncomputable section
open NumberField Module MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth

private theorem shiftCorr_fourTerms {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (J : Ideal (𝓞 K)) (h : Vec (𝓞 K) n) {B : ℝ} (bp : 0 < B)
    (S : Finset (Vec (𝓞 K) n))
    (covers : ∀ x, (fun i ↦ (x i : K)) ∈ integralBox K n ((2:ℝ)^finrank ℚ K*B) → x ∈ S) :
    let M := ((Real.exp 1)^Fintype.card (InfinitePlace K))^n
    let a := (J.absNorm:ℝ)⁻¹
    |corr F J B h| ≤ M^2*(((S.filter (fun x ↦ eval x F ∈ J ∧ eval (x+h) F ∈ J)).card:ℝ)
      +a*(S.filter (fun x ↦ eval x F ∈ J)).card+a*(S.filter (fun x ↦ eval (x+h) F ∈ J)).card+a^2*S.card) := by
  intro M a
  let W := boxWeight (K := K) (n := n) B
  let b (x : Vec (𝓞 K) n) : ℝ := if eval x F ∈ J then 1 else 0
  let t (x : Vec (𝓞 K) n) := W (x+h)*W x*(b (x+h)-a)*(b x-a)
  have finiteSum : corr F J B h = ∑ x ∈ S, t x := by
    apply finsum_eq_sum_of_support_subset
    intro x hx
    apply covers x ((shiftBoxWeight_bounds bp x).2.2 ?_)
    intro zero
    change t x ≠ 0 at hx
    exact hx (by simp [t,show W x = 0 from zero])
  have pa : 0 ≤ a := inv_nonneg.mpr (Nat.cast_nonneg _)
  have boundOne (x : Vec (𝓞 K) n) : |b x-a| ≤ b x+a := by
    have nb : 0 ≤ b x := by dsimp only [b]; split <;> norm_num
    simpa only [abs_of_nonneg pa,abs_of_nonneg nb] using abs_sub (b x) a
  have each (x : Vec (𝓞 K) n) : |t x| ≤ M^2*((if eval x F ∈ J ∧ eval (x+h) F ∈ J then (1:ℝ) else 0)
      +a*b x+a*b (x+h)+a^2) := by
    have w0 := shiftBoxWeight_bounds bp x
    have w1 := shiftBoxWeight_bounds bp (x+h)
    have hs : 0 ≤ b (x+h)+a := (abs_nonneg _).trans (boundOne (x+h))
    calc |t x| = (W (x+h)*W x)*(|b (x+h)-a| * |b x-a|) := by
           simp only [t,abs_mul,abs_of_nonneg (show 0 ≤ W x from w0.1),abs_of_nonneg (show 0 ≤ W (x+h) from w1.1)]
           ring
         _ ≤ (M*M)*((b (x+h)+a)*(b x+a)) :=
           mul_le_mul (mul_le_mul w1.2.1 w0.2.1 w0.1 (w1.1.trans w1.2.1))
             (mul_le_mul (boundOne _) (boundOne _) (abs_nonneg _) hs) (by positivity) (by positivity)
         _ = _ := by by_cases e : eval x F ∈ J <;> by_cases s : eval (x+h) F ∈ J <;> simp [b,e,s] <;> ring
  rw [finiteSum]
  apply (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun x _ ↦ each x).trans_eq ?_)
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,b,Finset.sum_boole,Finset.sum_const,nsmul_eq_mul]
  ring

/-- For every sufficiently large B and every prime J at the prescribed
scale at which the original cubic is geometrically irreducible, a
displacement with nonzero reduced polar costs O(B^(n-2)). No bound
on the displacement or restriction on the residue characteristic is needed. -/
theorem shiftProperCorrelation_bound (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 2 ≤ n) :
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (J : Ideal (𝓞 K)) (dyad : J ∈ primeDyad K (B^(6/5:ℝ))),
      letI : J.IsMaximal := dyad.2.1.isMaximal dyad.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n) (h : Vec (𝓞 K) n), geoForm 3 (map (Ideal.Quotient.mk J) F) →
        map (Ideal.Quotient.mk J) (shiftIntegralPolar F h) ≠ 0 → |corr F J B h| ≤ C*B^((n:ℝ)-2) := by
  let r := finrank ℚ K
  let W := (2:ℝ)^r
  let D := (3:ℝ)^r*W
  let M := ((Real.exp 1)^Fintype.card (InfinitePlace K))^n
  have w1 : 1 ≤ W := one_le_pow₀ (by norm_num)
  have d1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) w1
  obtain ⟨c,c1,grid⟩ := shiftCubic_grid n hn
  let U := c*D^n
  obtain ⟨B₀,large⟩ := eventually_atTop.mp (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).eventually_gt_atTop
    (W^2)).and (eventually_ge_atTop (1:ℝ)))
  refine ⟨M^2*(4*U),by dsimp [M,U]; positivity, B₀,?_⟩
  intro B high J dyad
  let : J.IsMaximal := dyad.2.1.isMaximal dyad.1
  let := Ideal.Quotient.field J
  intro F h geo nonvertex
  obtain ⟨room,bo⟩ := large B high
  have bp := zero_lt_one.trans_le bo
  have wb := one_le_mul_of_one_le_of_one_le w1 bo
  have diam : (2:ℝ)^r*(W*B) < J.absNorm := calc
    _ = W^2*B := by change W*(W*B)=_; ring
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
  have cover (x) (hx : (fun i ↦ (x i:K)) ∈ integralBox K n ((2:ℝ)^finrank ℚ K*B)) : x ∈ S :=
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
  apply (shiftCorr_fourTerms F J h bp S cover).trans
  change M^2*(_+a*_+a*_+a^2*(S.card:ℝ)) ≤ _
  let R := U*B^(n-2)
  rw [show M^2*(4*U)*B^(n-2) = M^2*(R+R+R+R) by dsimp only [R]; ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  convert! add_le_add (add_le_add (add_le_add joint (single _ (Nat.cast_nonneg _) left))
    (single _ (Nat.cast_nonneg _) right)) last using 1
  congr

end DimensionGrowth
