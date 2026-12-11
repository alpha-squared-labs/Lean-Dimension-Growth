/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftCorrelation
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionCongruenceBoxes
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Choose the shift prime using the unweighted number of cubic congruences
in any prescribed fixed enlargement of the original box. These counts can
be used after the endpoint open and physical cutoff are fixed. -/

public noncomputable section
open Module MvPolynomial NumberField Filter
open scoped Classical
namespace DimensionGrowth

@[expose] def physicalShiftBox (K : Type) [Field K] [NumberField K] (n : ℕ) (T : ℝ) : Set (Vec (𝓞 K) n) :=
  {x | (fun i ↦ (x i : K)) ∈ integralBox K n T}

theorem physicalShiftBox_bound (K : Type) [Field K] [NumberField K] (n : ℕ) {T : ℝ} (ht : 1 ≤ T) :
    CardBound (physicalShiftBox K n T) (((3:ℝ)^finrank ℚ K*T)^n) := by
  have side : CardBound {x : 𝓞 K | integralWidth (x:K) T} (3^finrank ℚ K*T) := by
    simpa [max_eq_right ht] using idealCosetWidth_card (⊤ : Ideal (𝓞 K)) top_ne_bot 0 T (zero_le_one.trans ht)
  have boxes := CardBound.pi (fun _ : Fin n ↦ side)
  apply (boxes.subset (fun x (hx : x ∈ physicalShiftBox K n T) i ↦ ⟨hx.1 i,hx.2 i⟩)).weaken
  rw [Fin.prod_const]

private theorem physicalShiftBox_exact (exactCounts : ShiftExactCubicCounts) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 4 ≤ n) (D : ℝ) (hd : 1 ≤ D) :
    ∃ C > (0:ℝ), ∀ F : Poly (𝓞 K) n, geoForm 3 (MvPolynomial.map (algebraMap (𝓞 K) K) F) →
      ∀ B ≥ (1:ℝ), CardBound {x ∈ physicalShiftBox K n (D*B) | eval x F = 0} (C*B^n/B^(6/5:ℝ)) := by
  obtain ⟨c,hc,bound⟩ := exactCounts K n hn
  let e := (n:ℝ)-3/2
  refine ⟨c*D^e,mul_pos hc (Real.rpow_pos_of_pos (zero_lt_one.trans_le hd) _),?_⟩
  intro F geo B one
  let f := MvPolynomial.map (algebraMap (𝓞 K) K) F
  have count := bound f geo (D*B) (one_le_mul_of_one_le_of_one_le hd one)
  let emb (x : Vec (𝓞 K) n) : Vec K n := fun i ↦ x i
  let Z := {x ∈ physicalShiftBox K n (D*B) | eval x F = 0}
  have inj : Function.Injective emb := fun _ _ h ↦ funext fun i ↦ RingOfIntegers.coe_injective (congrFun h i)
  have maps : Set.MapsTo emb Z (zeroBox f (D*B)) := by
    intro x hx
    exact ⟨hx.1,(MvPolynomial.map_eval (algebraMap (𝓞 K) K) x F).symm.trans (by rw [hx.2,map_zero])⟩
  refine ⟨Set.Finite.of_injOn maps inj.injOn count.1,((Nat.cast_le.mpr
    (Set.ncard_le_ncard_of_injOn _ maps inj.injOn count.1)).trans count.2).trans ?_⟩
  have drop : e ≤ (n:ℝ)-6/5 := by dsimp only [e]; linarith
  rw [Real.mul_rpow (zero_le_one.trans hd) (zero_le_one.trans one),← mul_assoc]
  change c*D^e*B^e ≤ _
  rw [mul_div_assoc,← Real.rpow_natCast B n,← Real.rpow_sub (zero_lt_one.trans_le one)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one drop) (by positivity)

/-- Simultaneous counting inside a specified dense pool of good primes. -/
theorem shiftPrime_falseAndCongruence_of_exactCounts (exactCounts : ShiftExactCubicCounts) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 4 ≤ n) (A W : ℝ) (hA : 1 ≤ A) (hw : 1 ≤ W) :
    ∃ C > (0:ℝ), ∀ B ≥ (2:ℝ), let L := B^(1/5:ℝ); let Q := B^(6/5:ℝ)
      1 ≤ Real.log Q → ∀ (D : Submodule K (Vec K n)) (F : Poly (𝓞 K) n),
      planeHeight D ≤ A*B^A → geoForm 3 (MvPolynomial.map (algebraMap (𝓞 K) K) F) →
      largeCoefficients (MvPolynomial.map (algebraMap (𝓞 K) K) F) (A*B^(19/25:ℝ)) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ P : Finset (Ideal (𝓞 K)),
      (∀ J ∈ P, J ∈ primeDyad K Q) → Q/(16*Real.log Q) ≤ P.card →
      ∃ J ∈ P, CardBound {h ∈ shiftPool (K := K) n I B | (fun i ↦ (h i : K)) ∉ D ∧ inReduction D J h}
        (C*L^n*Real.log Q/Q) ∧
        CardBound {x ∈ physicalShiftBox K n (W*B) | eval x F∈J} (C*B^n*Real.log Q/Q) := by
  classical
  let r := ((3:ℝ)^finrank ℚ K)^n
  let s := ((3:ℝ)^finrank ℚ K * W)^n
  obtain ⟨c,cc,exactZeros⟩ := physicalShiftBox_exact exactCounts K n hn W hw
  obtain ⟨h₁,one₁,shiftCert⟩ := shiftFalse_certificate K n A
  obtain ⟨h₂,one₂,polyCert⟩ := shiftCubic_valueNorm K n A W hA hw
  let H := max h₁ h₂
  let m := 32*(H/(6/5:ℝ))
  let C := max (m*r) (m*s+c)
  have hH : 0 < H := zero_lt_one.trans_le (one₁.trans (le_max_left ..))
  have pm : 0 < m := by dsimp [m]; positivity
  have pr : 0 < r := by dsimp [r]; positivity
  have ps : 0 < s := by dsimp only [s]; positivity
  refine ⟨C,(mul_pos pm pr).trans_le (le_max_left ..),?_⟩
  intro B big L Q logOne D F height geo coeff I inI P dyad density
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have lo : 1 ≤ L := Real.one_le_rpow bo (by norm_num)
  have qo : 1 ≤ Q := Real.one_le_rpow bo (by norm_num)
  have pq := zero_lt_one.trans_le qo
  have pl := zero_lt_one.trans_le logOne
  have pn : 0 < (P.card:ℝ) := (div_pos pq (by positivity)).trans_le density
  have inverse : 2*(H/(6/5:ℝ))/P.card ≤ m*(Real.log Q/Q) := by
    apply (div_le_iff₀ pn).mpr
    calc
      _ = m*(Real.log Q/Q)*(Q/(16*Real.log Q)) := by dsimp only [m]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left density (mul_nonneg pm.le (div_nonneg pl.le pq.le))
  have width : B/I.absNorm ≤ L := by
    have ip := (Real.rpow_pos_of_pos bp (4/5:ℝ)).trans_le inI.2.2.1
    apply (div_le_iff₀ ip).mpr
    calc
      B = L*B^(4/5:ℝ) := by dsimp only [L]; rw [← Real.rpow_add bp]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left inI.2.2.1 (zero_le_one.trans lo)
  let Z := {h ∈ shiftPool (K := K) n I B | (fun i ↦ (h i : K)) ∉ D}
  have sb : CardBound Z (r*L^n) := (shiftPool_count n inI.1 bp.le lo width).subset (fun _ h ↦ h.1)
  let S := sb.1.toFinset
  have wb : 1 ≤ W*B := one_le_mul_of_one_le_of_one_le hw bo
  have xb : CardBound (physicalShiftBox K n (W*B)) (s*B^n) := by
    simpa only [s,← mul_assoc,mul_pow] using physicalShiftBox_bound K n wb
  let X := xb.1.toFinset
  let T := X.filter (fun x ↦ eval x F ≠ 0)
  have ns : (S.card:ℝ) ≤ r*L^n := by simpa only [S,← Set.ncard_eq_toFinset_card] using sb.2
  have nx : (X.card:ℝ) ≤ s*B^n := by simpa only [X,← Set.ncard_eq_toFinset_card] using xb.2
  have nt : (T.card:ℝ) ≤ s*B^n := (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans nx
  obtain ⟨J,mem,hj,gj⟩ := shiftPrime_simultaneous S T P (Finset.card_pos.mp (Nat.cast_pos.mp pn))
    (fun h J ↦ inReduction D J h) (fun x J ↦ eval x F ∈ J) (β := (6/5:ℝ)) (H := H)
    (by linarith : 1 < B) (by norm_num) hH.le (mul_pos pr (pow_pos (zero_lt_one.trans_le lo) _))
    (mul_pos ps (pow_pos bp _)) ns nt dyad (by
      intro h hh
      obtain ⟨sh,out⟩ := sb.1.mem_toFinset.mp hh
      obtain ⟨z,nz,sz,test⟩ := shiftCert B big D height h sh.2 out
      exact ⟨z,nz,sz.trans (Real.rpow_le_rpow_of_exponent_le bo (le_max_left ..)),fun J _ ↦ test J⟩) (by
      intro x hx
      obtain ⟨inX,nz⟩ := Finset.mem_filter.mp hx
      have sz := polyCert B big F geo.1 coeff x (xb.1.mem_toFinset.mp inX)
      exact ⟨_,nz,sz.trans (Real.rpow_le_rpow_of_exponent_le bo (le_max_right ..)),fun _ _ h ↦ h⟩)
  let w := Real.log Q/Q
  have pw : 0 ≤ w := div_nonneg pl.le pq.le
  refine ⟨J,mem,?_,?_⟩
  · have eq : {h ∈ shiftPool (K := K) n I B | (fun i ↦ (h i : K)) ∉ D ∧ inReduction D J h} =
        (S.filter (fun h ↦ inReduction D J h) : Set _) := by
      ext h
      simp only [S,Finset.mem_coe,Finset.mem_filter,Set.Finite.mem_toFinset,Z,Set.mem_ofPred_eq,and_assoc]
    rw [eq]
    refine ⟨Finset.finite_toSet _,?_⟩
    rw [Set.ncard_coe_finset]
    calc
      _ ≤ (m*w)*(r*L^n) := hj.trans (mul_le_mul_of_nonneg_right inverse (by positivity))
      _ = (m*r)*L^n*w := by ring
      _ ≤ C*L^n*w := by gcongr; exact le_max_left ..
      _ = _ := by dsimp only [w]; ring
  · let E := X.filter (fun x ↦ eval x F = 0)
    have eq : (E : Set _) = {x ∈ physicalShiftBox K n (W*B) | eval x F = 0} := by
      ext x; simp only [E,X,Finset.mem_coe,Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    have ez := (exactZeros F geo B bo).2
    rw [←eq,Set.ncard_coe_finset] at ez
    have part : X.filter (fun x ↦ eval x F ∈ J) ⊆ (T.filter (fun x ↦ eval x F ∈ J)) ∪ E := by
      intro x hx
      obtain ⟨h,xj⟩ := Finset.mem_filter.mp hx
      by_cases z : eval x F = 0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,z⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h,z⟩,xj⟩)
    have cnt : ((X.filter (fun x ↦ eval x F ∈ J)).card:ℝ) ≤ (m*s+c)*B^n*w := calc
      _ ≤ ((T.filter (fun x ↦ eval x F ∈ J)).card:ℝ)+E.card := by
        exact_mod_cast (Finset.card_le_card part).trans (Finset.card_union_le ..)
      _ ≤ (m*w)*(s*B^n) + c*B^n/Q :=
        add_le_add (gj.trans (mul_le_mul_of_nonneg_right inverse (by positivity))) ez
      _ ≤ (m*w)*(s*B^n) + c*B^n*w := by
        apply add_le_add_right
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left ((one_mul Q⁻¹).symm.le.trans
          (by simpa only [w,div_eq_mul_inv] using mul_le_mul_of_nonneg_right logOne (inv_nonneg.mpr pq.le))) (by positivity)
      _ = _ := by ring
    have eqJ : {x ∈ physicalShiftBox K n (W*B) | eval x F∈J} =
        (X.filter (fun x ↦ eval x F∈J) : Set _) := by
      ext; simp [X]
    rw [eqJ]
    refine ⟨Finset.finite_toSet _,?_⟩
    rw [Set.ncard_coe_finset]
    calc _ ≤ (m*s+c)*B^n*w := cnt
         _ ≤ C*B^n*w := by gcongr; exact le_max_right ..
         _ = _ := by dsimp only [w]; ring

theorem shiftPrime_falseAndCongruence_pool (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 4 ≤ n) (A W : ℝ) (hA : 1 ≤ A) (hw : 1 ≤ W) :
    ∃ C > (0:ℝ), ∀ B ≥ (2:ℝ), let L := B^(1/5:ℝ); let Q := B^(6/5:ℝ)
      1 ≤ Real.log Q → ∀ (D : Submodule K (Vec K n)) (F : Poly (𝓞 K) n),
      planeHeight D ≤ A*B^A → geoForm 3 (MvPolynomial.map (algebraMap (𝓞 K) K) F) →
      largeCoefficients (MvPolynomial.map (algebraMap (𝓞 K) K) F) (A*B^(19/25:ℝ)) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ P : Finset (Ideal (𝓞 K)),
      (∀ J ∈ P, J ∈ primeDyad K Q) → Q/(16*Real.log Q) ≤ P.card →
      ∃ J ∈ P, CardBound {h ∈ shiftPool (K := K) n I B | (fun i ↦ (h i : K)) ∉ D ∧ inReduction D J h}
        (C*L^n*Real.log Q/Q) ∧
        CardBound {x ∈ physicalShiftBox K n (W*B) | eval x F∈J} (C*B^n*Real.log Q/Q) :=
  shiftPrime_falseAndCongruence_of_exactCounts (shiftExactCubicCounts_of_published pub) K n hn A W hA hw

/-- The chosen prime avoids the prescribed certificate, preserves the cubic
and controls both false shifts and the unweighted congruence count on W B. -/
theorem shiftPrime_rawCounts_of_exactCounts (exactCounts : ShiftExactCubicCounts) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 4 ≤ n) (A W : ℝ) (hA : 1 ≤ A) (hw : 1 ≤ W) (T : ℝ) :
    ∃ C B₀ : ℝ, 0 < C ∧ ∀ B ≥ B₀, let L := B^(1/5:ℝ); let Q := B^(6/5:ℝ)
      ∀ (D : Submodule K (Vec K n)) (F : Poly (𝓞 K) n),
      planeHeight D ≤ A*B^A → geoForm 3 (MvPolynomial.map (algebraMap (𝓞 K) K) F) →
      largeCoefficients (MvPolynomial.map (algebraMap (𝓞 K) K) F) (A*B^(19/25:ℝ)) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ t : 𝓞 K, t≠0 → ((Ideal.span {t}).absNorm:ℝ) ≤ B^T →
        ∃ J ∈ primeDyad K Q, J ≠ I ∧ t∉J ∧
        (∀ (k : Type) [Field k] (φ : 𝓞 K →+* k), RingHom.ker φ = J → geoForm 3 (MvPolynomial.map φ F)) ∧
        CardBound {h ∈ shiftPool (K := K) n I B | (fun i ↦ (h i : K)) ∉ D ∧ inReduction D J h}
          (C*L^n*Real.log Q/Q) ∧
          CardBound {x ∈ physicalShiftBox K n (W*B) | eval x F∈J} (C*B^n*Real.log Q/Q) := by
  obtain ⟨H,hH,certificate⟩ := shiftCubic_reductionCertificate K n A
  obtain ⟨C,hC,counts⟩ := shiftPrime_falseAndCongruence_of_exactCounts exactCounts K n hn A W hA hw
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

theorem shiftPrime_rawCounts_avoiding (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 4 ≤ n) (A W : ℝ) (hA : 1 ≤ A) (hw : 1 ≤ W) (T : ℝ) :
    ∃ C B₀ : ℝ, 0 < C ∧ ∀ B ≥ B₀, let L := B^(1/5:ℝ); let Q := B^(6/5:ℝ)
      ∀ (D : Submodule K (Vec K n)) (F : Poly (𝓞 K) n),
      planeHeight D ≤ A*B^A → geoForm 3 (MvPolynomial.map (algebraMap (𝓞 K) K) F) →
      largeCoefficients (MvPolynomial.map (algebraMap (𝓞 K) K) F) (A*B^(19/25:ℝ)) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ t : 𝓞 K, t≠0 → ((Ideal.span {t}).absNorm:ℝ) ≤ B^T →
        ∃ J ∈ primeDyad K Q, J ≠ I ∧ t∉J ∧
        (∀ (k : Type) [Field k] (φ : 𝓞 K →+* k), RingHom.ker φ = J → geoForm 3 (MvPolynomial.map φ F)) ∧
        CardBound {h ∈ shiftPool (K := K) n I B | (fun i ↦ (h i : K)) ∉ D ∧ inReduction D J h}
          (C*L^n*Real.log Q/Q) ∧
          CardBound {x ∈ physicalShiftBox K n (W*B) | eval x F∈J} (C*B^n*Real.log Q/Q) :=
  shiftPrime_rawCounts_of_exactCounts (shiftExactCubicCounts_of_published pub) K n hn A W hA hw T

end DimensionGrowth
