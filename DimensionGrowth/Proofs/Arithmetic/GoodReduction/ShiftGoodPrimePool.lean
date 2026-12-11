/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftPrimeDiagonal
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.GoodReductionCertificate
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights

/-! The prime for both counts in the quadric-span count in effective rank at least ten can be
chosen to preserve geometric irreducibility of the original cubic. The certificate deletes a
bounded number of primes from the full norm interval. -/

public noncomputable section
open NumberField MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth

theorem shiftCubic_reductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) :
    ∃ H ≥ (1:ℝ), ∀ B ≥ (2:ℝ), ∀ F : Poly (𝓞 K) n,
      let f := MvPolynomial.map (algebraMap (𝓞 K) K) F
      geoForm 3 f → largeCoefficients f (A*B^(19/25:ℝ)) →
      ∃ z : 𝓞 K, z ≠ 0 ∧ ((Ideal.span {z}).absNorm:ℝ) ≤ B^H ∧
        ∀ (k : Type) [Field k] (φ : 𝓞 K →+* k), φ z ≠ 0 → geoForm 3 (MvPolynomial.map φ F) := by
  obtain ⟨d,cert⟩ := otherPrime_reductionCertificate K n 3 (by decide)
  obtain ⟨t,one,width⟩ := constant_times_power_bound A (19/25)
  refine ⟨max 1 (t*d),le_max_left ..,?_⟩
  intro B two F f geo coeff
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have wide : 2 ≤ B^t := two.trans (by simpa using Real.rpow_le_rpow_of_exponent_le bo one)
  have intHom : F.IsHomogeneous 3 := IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1
  have nz : F ≠ 0 := fun hz ↦ geo.2.ne_zero (by simp [geometric,f,hz])
  have large : largeCoefficients f (B^t) := fun e he ↦ ⟨(coeff e he).1,
    fun v ↦ ((coeff e he).2 v).trans (width B two)⟩
  obtain ⟨z,nonzero,norm,reduce⟩ := (cert (B^t) F wide (intHom.totalDegree nz) geo.2 large).1
  refine ⟨z,nonzero,norm.trans ?_,fun k _ φ unit ↦ ⟨intHom.map _,(reduce k φ unit).2⟩⟩
  rw [← Real.rpow_mul_natCast bp.le]
  exact Real.rpow_le_rpow_of_exponent_le bo (le_max_right ..)

/-- Removing the prime divisors of a certificate of norm at most B^H
leaves at least Q/(16 log Q) candidates. The threshold is independent
of the certificate and the equation. -/
theorem shiftPrime_retainedPool (K : Type) [Field K] [NumberField K] {β H : ℝ}
    (hb : 0 < β) (hH : 0 < H) :
    ∀ᶠ B : ℝ in atTop, let Q := B^β
      ∀ z : 𝓞 K, z ≠ 0 → ((Ideal.span {z}).absNorm:ℝ) ≤ B^H →
        ∃ P : Finset (Ideal (𝓞 K)), (∀ J ∈ P, J ∈ primeDyad K Q ∧ z ∉ J) ∧
          Q/(16*Real.log Q) ≤ P.card := by
  classical
  let M := H/β
  have pos : 0 < M := div_pos hH hb
  have growth := tendsto_rpow_atTop hb
  have tiny := Real.isLittleO_log_id_atTop.def (show 0 < (16*M)⁻¹ by positivity)
  filter_upwards [eventually_gt_atTop (1:ℝ),growth.eventually (primeDyad_lower K),
    growth.eventually tiny] with B big primes small
  intro Q z nz sz
  have bpos := zero_lt_one.trans big
  have qbig : 1 < Q := Real.one_lt_rpow big hb
  have lp := Real.log_pos qbig
  change ‖Real.log Q‖ ≤ (16*M)⁻¹*‖Q‖ at small
  rw [Real.norm_of_nonneg lp.le,Real.norm_of_nonneg (zero_lt_one.trans qbig).le] at small
  have cost : M ≤ Q/(16*Real.log Q) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (16*M)*Real.log Q := by ring
      _ ≤ (16*M)*((16*M)⁻¹*Q) := mul_le_mul_of_nonneg_left small (by positivity)
      _ = Q := by field_simp
  let P := (primeDyad_finite K Q).toFinset
  let T := P.filter (fun J ↦ z ∈ J)
  let G := P.filter (fun J ↦ z ∉ J)
  have bad := shiftCertificate_primeCount big hb z nz sz
  have nexc : (T.card:ℝ) ≤ M := by
    have eq : (T : Set _) = {J ∈ primeDyad K Q | z ∈ J} := by ext; simp [T,P]
    rw [← Set.ncard_coe_finset,eq]
    exact bad.2
  have split : (T.card:ℝ) + (G.card:ℝ) = (P.card:ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := P) (p := fun J ↦ z ∈ J)
  have total : 2*(Q/(16*Real.log Q)) ≤ (P.card:ℝ) := by
    rw [show P.card = (primeDyad K Q).ncard from (Set.ncard_eq_toFinset_card _ _).symm]
    apply le_trans _ primes
    change 2*(Q/(16*Real.log Q)) ≤ (1/8:ℝ)*Q/Real.log Q
    ring_nf
    norm_num
  refine ⟨G,fun J h ↦ ⟨(primeDyad_finite K Q).mem_toFinset.mp (Finset.mem_filter.mp h).1,
    (Finset.mem_filter.mp h).2⟩,?_⟩
  linarith only [total,cost,nexc,split]

/-- In a dyad above p₀^[K:ℚ], every residue field realization has
characteristic greater than p₀. This also applies after extending
the residue field to its algebraic closure. -/
theorem shiftPrime_largeCharacteristic (K : Type) [Field K] [NumberField K] {p₀ : ℕ} {Q : ℝ}
    (large : (p₀:ℝ)^(Module.finrank ℚ K) < Q) {J : Ideal (𝓞 K)} (dyad : J∈primeDyad K Q)
    {k : Type} [Field k] (φ : 𝓞 K →+* k) (ker : RingHom.ker φ=J) : p₀ < ringChar k := by
  have mem (a : ℕ) : (a:𝓞 K) ∈ J ↔ ringChar k ∣ a := by
    rw [←ker]
    change φ (a:𝓞 K)=0 ↔ _
    rw [map_natCast,CharP.cast_eq_zero_iff k (ringChar k)]
  have divides := (mem J.absNorm).mp J.absNorm_mem
  have pos : 0 < ringChar k := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,zero_dvd_iff] at divides
    exact dyad.1 (Ideal.absNorm_eq_zero_iff.mp divides)
  have hd := Ideal.absNorm_dvd_absNorm_of_le
    (J.span_singleton_le_iff_mem.mpr ((mem (ringChar k)).mpr dvd_rfl))
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank] at hd
  have size := Nat.le_of_dvd (pow_pos pos _) hd
  by_contra! small
  have cap : (J.absNorm:ℝ) ≤ (p₀:ℝ)^(Module.finrank ℚ K) := by
    exact_mod_cast size.trans (Nat.pow_le_pow_left small _)
  exact large.not_ge (dyad.2.2.1.trans cap)

/-- The large prime retains any prescribed nonzero algebraic integer
of norm at most B^T, including one chosen separately for each small
prime I. It also preserves absolute irreducibility and supplies both
averaged estimates at the original scales. -/
theorem shiftPrime_goodCounts_avoiding (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 4 ≤ n) (A : ℝ) (hA : 1 ≤ A) (T : ℝ) :
    ∃ C B₀ : ℝ, 0 < C ∧ ∀ B ≥ B₀, let L := B^(1/5:ℝ); let Q := B^(6/5:ℝ)
      ∀ (D : Submodule K (Vec K n)) (F : Poly (𝓞 K) n),
      planeHeight D ≤ A*B^A → geoForm 3 (MvPolynomial.map (algebraMap (𝓞 K) K) F) →
      largeCoefficients (MvPolynomial.map (algebraMap (𝓞 K) K) F) (A*B^(19/25:ℝ)) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ t : 𝓞 K, t≠0 → ((Ideal.span {t}).absNorm:ℝ) ≤ B^T →
        ∃ J ∈ primeDyad K Q, J ≠ I ∧ t∉J ∧
        (∀ (k : Type) [Field k] (φ : 𝓞 K →+* k), RingHom.ker φ = J → geoForm 3 (MvPolynomial.map φ F)) ∧
        CardBound {h ∈ shiftPool (K := K) n I B | (fun i ↦ (h i : K)) ∉ D ∧ inReduction D J h}
          (C*L^n*Real.log Q/Q) ∧ |corr F J B 0| ≤ C*B^n*Real.log Q/Q := by
  obtain ⟨H,hH,certificate⟩ := shiftCubic_reductionCertificate K n A
  obtain ⟨C,hC,counts⟩ := shiftPrime_falseAndDiagonal_pool pub K n hn A hA
  have growth := tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5)
  obtain ⟨B₀,high⟩ := eventually_atTop.mp (((eventually_ge_atTop (2:ℝ)).and
    ((Real.tendsto_log_atTop.comp growth).eventually_ge_atTop 1)).and
    (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).eventually_gt_atTop 2).and
    (shiftPrime_retainedPool K (by norm_num : (0:ℝ)<6/5)
      (add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hH) (le_max_left 0 T)))))
  refine ⟨C,B₀,hC,?_⟩
  intro B enough L Q D F height geo coeff I smallPrime t nt st
  obtain ⟨⟨big,logOne⟩,separate,many⟩ := high B enough
  have bp : 0 < B := by linarith
  obtain ⟨z,nz,sz,reduce⟩ := certificate B big F geo coeff
  have size : ((Ideal.span {z*t}).absNorm:ℝ) ≤ B^(H+max 0 T) := by
    rw [← Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,Real.rpow_add bp]
    exact mul_le_mul sz (st.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right ..)))
      (Nat.cast_nonneg _) (Real.rpow_nonneg bp.le _)
  obtain ⟨P,good,density⟩ := many (z*t) (mul_ne_zero nz nt) size
  obtain ⟨J,inP,shifts,diag⟩ := counts B big logOne D F height geo coeff I smallPrime P
    (fun J mem ↦ (good J mem).1) density
  obtain ⟨inJ,survives⟩ := good J inP
  have goodZ : z ∉ J := fun mem ↦ survives (J.mul_mem_right t mem)
  have goodT : t ∉ J := fun mem ↦ survives (J.mul_mem_left z mem)
  refine ⟨J,inJ,?_,goodT,fun k _ φ ker ↦ reduce k φ (fun zero ↦ goodZ (ker ▸ zero)),shifts,diag⟩
  rintro rfl
  have sep : 2*B^(4/5:ℝ) < Q := calc
    _ < B^(2/5:ℝ)*B^(4/5:ℝ) := mul_lt_mul_of_pos_right separate (Real.rpow_pos_of_pos bp _)
    _ = Q := by rw [← Real.rpow_add bp]; norm_num [Q]
  exact sep.not_ge (inJ.2.2.1.trans smallPrime.2.2.2)

/-- The same large prime supplies the two original estimates and an
absolutely irreducible reduction in each residue field realization. -/
theorem shiftPrime_goodCounts (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 4 ≤ n) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C B₀ : ℝ, 0 < C ∧ ∀ B ≥ B₀, let L := B^(1/5:ℝ); let Q := B^(6/5:ℝ)
      ∀ (D : Submodule K (Vec K n)) (F : Poly (𝓞 K) n),
      planeHeight D ≤ A*B^A → geoForm 3 (MvPolynomial.map (algebraMap (𝓞 K) K) F) →
      largeCoefficients (MvPolynomial.map (algebraMap (𝓞 K) K) F) (A*B^(19/25:ℝ)) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∃ J ∈ primeDyad K Q, J ≠ I ∧
        (∀ (k : Type) [Field k] (φ : 𝓞 K →+* k), RingHom.ker φ = J → geoForm 3 (MvPolynomial.map φ F)) ∧
        CardBound {h ∈ shiftPool (K := K) n I B | (fun i ↦ (h i : K)) ∉ D ∧ inReduction D J h}
          (C*L^n*Real.log Q/Q) ∧ |corr F J B 0| ≤ C*B^n*Real.log Q/Q := by
  obtain ⟨C,B₀,pos,bound⟩ := shiftPrime_goodCounts_avoiding pub K n hn A hA 0
  refine ⟨C,B₀,pos,?_⟩
  intro B big L Q D F plane geo coeff I inI
  obtain ⟨J,mem,distinct,_,good⟩ := bound B big D F plane geo coeff I inI 1 one_ne_zero (by simp)
  exact ⟨J,mem,distinct,good⟩

end DimensionGrowth
