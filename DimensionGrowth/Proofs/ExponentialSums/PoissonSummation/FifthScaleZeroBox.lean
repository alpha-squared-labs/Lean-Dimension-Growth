/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.DeletedEndpointBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftCorrelation
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.IdealShifts
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Recover the original integral zeros from the signed, masked sum
used in two-prime differencing. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The real part of the residue-field indicator is precisely the original
ideal congruence centered at the reciprocal norm and restricted to the open. -/
theorem centered_reduction_re {K : Type} [Field K] [NumberField K] {n : ℕ}
    (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)] (F : Poly (𝓞 K) n)
    (S : Set (Vec (𝓞 K ⧸ Q) n)) (x : Vec (𝓞 K) n) :
    letI := Ideal.Quotient.field Q
    (centered (map (Ideal.Quotient.mk Q) F) S ((Ideal.Quotient.mk Q) ∘ x)).re =
      if (Ideal.Quotient.mk Q) ∘ x∈S then integralCentered F Q x else 0 := by
  let _ := Ideal.Quotient.field Q
  let φ := Ideal.Quotient.mk Q
  have evaluate : eval (φ ∘ x) (map φ F)=0 ↔ eval x F∈Q := by
    rw [←MvPolynomial.map_eval]; exact Ideal.Quotient.eq_zero_iff_mem
  have card : Fintype.card (𝓞 K ⧸ Q)=Q.absNorm := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  change (centered (map φ F) S (φ ∘ x)).re=_
  by_cases on : φ ∘ x∈S <;> by_cases zero : eval x F∈Q <;>
    simp [centered,integralCentered,φ] at on evaluate ⊢ <;>
    simp [on,evaluate,zero,card,←Complex.ofReal_natCast,←Complex.ofReal_inv]

/-- The masked physical weight lies under the unmasked envelope used for
the exceptional shifts and for the diagonal at the same prime. -/
theorem centered_reduction_weight_bound {K : Type} [Field K] [NumberField K] {n : ℕ}
    (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)] (F : Poly (𝓞 K) n)
    (S : Set (Vec (𝓞 K ⧸ Q) n)) (x : Vec (𝓞 K) n) (w : ℝ) (low : 0≤w) (high : w≤1) :
    letI := Ideal.Quotient.field Q
    |w*(centered (map (Ideal.Quotient.mk Q) F) S ((Ideal.Quotient.mk Q) ∘ x)).re| ≤
      |integralCentered F Q x| := by
  let _ := Ideal.Quotient.field Q
  rw [centered_reduction_re,abs_mul,abs_of_nonneg low]
  split
  · exact mul_le_of_le_one_left (abs_nonneg _) high
  · simp

/-- The small-prime congruence support may be enlarged by a fixed amount
so that the packing estimate applies throughout its whole dyadic window. -/
theorem fifthScale_centering_mean (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) (hA : 1≤A) :
    ∃ C > (0:ℝ), ∀ B ≥ (1:ℝ), ∀ (P Q : Ideal (𝓞 K)), P∈primeDyad K (B^(4/5:ℝ)) →
      Q∈primeDyad K (B^(6/5:ℝ)) → ∀ F : Poly (𝓞 K) n, map (Ideal.Quotient.mk P) F≠0 →
      (map (Ideal.Quotient.mk P) F).totalDegree≤3 → ∃ T : Finset (Vec (𝓞 K) n),
        (∀ x, x∈T ↔ eval x F∈P ∧ ∀ i, integralWidth (x i:K) ((A+2)*B)) ∧
        (T.card:ℝ)*(Q.absNorm:ℝ)⁻¹ ≤ C*B^((n:ℝ)-2) := by
  let D := (3:ℝ)^finrank ℚ K*(A+2)
  have dp : 0<D := mul_pos (by positivity) (by linarith)
  refine ⟨3*D^n,by positivity,?_⟩
  intro B one P Q small big F nz deg
  let : P.IsMaximal := small.2.1.isMaximal small.1
  have bp := zero_lt_one.trans_le one
  have pp : 0<(P.absNorm:ℝ) := (Real.rpow_pos_of_pos bp _).trans_le small.2.2.1
  have qp : 0<(Q.absNorm:ℝ) := (Real.rpow_pos_of_pos bp _).trans_le big.2.2.1
  have room : (P.absNorm:ℝ)≤(A+2)*B := calc
    _ ≤ 2*B^(4/5:ℝ) := small.2.2.2
    _ ≤ 2*B := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le one (by norm_num : (4/5:ℝ)≤1)).trans_eq
      (Real.rpow_one B)) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) bp.le
  have bound := polynomialCongruenceBox_card P small.1 F nz room
  let T := bound.1.toFinset
  refine ⟨T,fun x ↦ bound.1.mem_toFinset,?_⟩
  have card : (T.card:ℝ) ≤ 3*(D*B)^n/(P.absNorm:ℝ) := by
    have count : (T.card:ℝ) ≤ (map (Ideal.Quotient.mk P) F).totalDegree*(D*B)^n/(P.absNorm:ℝ) := by
      simpa only [T,←Set.ncard_eq_toFinset_card,D,mul_assoc] using bound.2
    exact count.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show ((map (Ideal.Quotient.mk P) F).totalDegree:ℝ)≤3 by exact_mod_cast deg)
      (show 0≤(D*B)^n by positivity)) pp.le)
  have product : B^(2:ℝ)≤(P.absNorm:ℝ)*Q.absNorm := calc
    _ = B^(4/5:ℝ)*B^(6/5:ℝ) := by rw [←Real.rpow_add bp]; norm_num
    _ ≤ _ := mul_le_mul small.2.2.1 big.2.2.1 (Real.rpow_nonneg bp.le _) pp.le
  calc
    _ ≤ (3*(D*B)^n/(P.absNorm:ℝ))*(Q.absNorm:ℝ)⁻¹ := mul_le_mul_of_nonneg_right card (inv_nonneg.mpr qp.le)
    _ = (3*D^n)*B^n/((P.absNorm:ℝ)*Q.absNorm) := by rw [mul_pow]; ring
    _ ≤ (3*D^n)*B^n/B^(2:ℝ) := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos bp _) product
    _ = _ := by rw [Real.rpow_sub bp,Real.rpow_natCast]; ring

private theorem signedCount {α : Type*} (T G : Finset α) (A : Set α) (f : α →₀ ℝ) (μ : ℝ)
    (inside : G⊆T) (admissible : ∀ x∈T, x∈A) (cover : ∀ x∈f.support, x∈A → x∈T)
    (unit : ∀ x∈G, f x=1-μ) (lower : ∀ x∈T, -μ≤f x) :
    (G.card:ℝ)≤|∑ x∈f.support, A.indicator (fun y ↦ f y) x| + (T.card:ℝ)*μ := by
  have sumEq : (∑ x∈T, f x)=∑ x∈f.support, A.indicator (fun y ↦ f y) x := by
    simp only [Set.indicator_apply,←Finset.sum_filter]
    symm
    apply Finset.sum_subset (fun x hx ↦ cover x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
    intro x ht miss
    exact Finsupp.notMem_support_iff.mp (fun hx ↦ miss (Finset.mem_filter.mpr ⟨hx,admissible x ht⟩))
  have filter : T.filter (fun x ↦ x∈G)=G := by ext x; simp only [Finset.mem_filter]; exact ⟨And.right,fun hx ↦ ⟨inside hx,hx⟩⟩
  calc
    _ = ∑ x∈T, (if x∈G then (1:ℝ) else 0) := by rw [←Finset.sum_filter,filter]; simp
    _ ≤ ∑ x∈T, (f x+μ) := Finset.sum_le_sum fun x hx ↦ by
      by_cases hit : x∈G
      · simp [hit,unit x hit]
      · rw [ite_eq_right hit]; linarith [lower x hx]
    _ = (∑ x∈f.support, A.indicator (fun y ↦ f y) x)+(T.card:ℝ)*μ := by
      rw [Finset.sum_add_distrib,sumEq,Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := add_le_add (le_abs_self _) le_rfl

/-- Passing to K-points represents every integral coordinate uniquely by
an element of the ring of integers, with the same equation and box. -/
theorem zeroBox_integral_image {K : Type} [Field K] [NumberField K] {n : ℕ} (F : Poly (𝓞 K) n) (B : ℝ) :
    zeroBox (map (algebraMap (𝓞 K) K) F) B =
      (fun (x : Vec (𝓞 K) n) i ↦ (x i:K)) '' {x | (fun i ↦ (x i:K)) ∈ integralBox K n B ∧ eval x F=0} := by
  let φ := algebraMap (𝓞 K) K
  ext y
  constructor
  · intro ⟨box,zero⟩
    let x (i : Fin n) : 𝓞 K := ⟨y i,box.1 i⟩
    refine ⟨x,⟨box,?_⟩,rfl⟩
    apply RingOfIntegers.coe_injective (K:=K)
    change φ (eval x F)=0
    exact (MvPolynomial.map_eval φ x F).trans zero
  · rintro ⟨x,⟨box,zero⟩,rfl⟩
    exact ⟨box,(MvPolynomial.map_eval φ x F).symm.trans (by rw [zero,map_zero])⟩

/-- For the original equation and the chosen endpoint open, the absolute
small-prime signed sum recovers all integral zeros with an additive
O(B^(n−2)) error uniform in both primes, the cubic and the open. -/
theorem fifthScaleZeroBox_from_centered (K : Type) [Field K] [NumberField K] (n b : ℕ)
    (hn : 2≤n) (A : ℝ) (hA : 1≤A) :
    ∃ C B₀ : ℝ, 0<C ∧ ∀ B ≥ B₀, ∀ (P Q : Ideal (𝓞 K)), P∈primeDyad K (B^(4/5:ℝ)) →
      ∀ (big : Q∈primeDyad K (B^(6/5:ℝ))),
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ [Fintype (𝓞 K ⧸ Q)] (F : Poly (𝓞 K) n) (H : Submodule (Alg (𝓞 K ⧸ Q)) (Vec (Alg (𝓞 K ⧸ Q)) n))
        (O : Set (Vec (Alg (𝓞 K ⧸ Q)) n)), map (Ideal.Quotient.mk P) F≠0 →
        (map (Ideal.Quotient.mk P) F).totalDegree≤3 → geoForm 3 (map (Ideal.Quotient.mk Q) F) →
        admissibleOpen H O b →
        let g := fun x : Vec (𝓞 K) n ↦ (centered (map (Ideal.Quotient.mk Q) F) {y | geomGrid O y}
          ((Ideal.Quotient.mk Q) ∘ x)).re
        ∀ (W : Vec (𝓞 K) n → ℝ) (f : Vec (𝓞 K) n →₀ ℝ), (∀ x, 0≤W x ∧ W x≤1) →
          (∀ x, f x=W x*g x) → (∀ x, (∀ i, integralWidth (x i:K) B) → f x=g x) →
          (∀ x∈f.support, ∀ i, integralWidth (x i:K) (A*B)) →
          let smallLocus := {x : Vec (𝓞 K) n | eval x F∈P}
          let E := ∑ x∈f.support, smallLocus.indicator (fun y ↦ f y) x
          CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (|E|+C*B^((n:ℝ)-2)) := by
  obtain ⟨c,cp,mean⟩ := fifthScale_centering_mean K n A hA
  obtain ⟨d,dp,B₁,deleted⟩ := deletedEndpointBox_dyad K n b hn 1 le_rfl
  refine ⟨c+d,max 1 B₁,add_pos cp dp,?_⟩
  intro B large P Q small big
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ F H O nz degree geo adm g W f unit rep inside support smallLocus E
  have bo := (le_max_left ..).trans large
  have bp := zero_lt_one.trans_le bo
  obtain ⟨T,memT,mass⟩ := mean B bo P Q small big F nz degree
  have bad := deleted B ((le_max_right ..).trans large) Q big F H O geo adm
  simp only [one_mul] at bad
  let φ := Ideal.Quotient.mk Q
  let Z := {x : Vec (𝓞 K) n | (fun i ↦ (x i:K)) ∈ integralBox K n B ∧ eval x F=0}
  let G := {x ∈ Z | geomGrid O (φ ∘ x)}
  let μ := (Q.absNorm:ℝ)⁻¹
  have mp : 0≤μ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have onGood {x} (hx : x∈G) (i) : integralWidth (x i:K) B := ⟨hx.1.1.1 i,hx.1.1.2 i⟩
  have wider : B≤(A+2)*B := le_mul_of_one_le_left bp.le (by linarith)
  have goodSub : G ⊆ (T : Set _) := by
    intro x hx
    exact (memT x).mpr ⟨hx.1.2 ▸ P.zero_mem,fun i ↦ ⟨(onGood hx i).1,fun v ↦ ((onGood hx i).2 v).trans wider⟩⟩
  let gf := T.finite_toSet.subset goodSub
  have indicator (x) : g x=if geomGrid O (φ ∘ x) then integralCentered F Q x else 0 :=
    centered_reduction_re Q F {y | geomGrid O y} x
  have boundGood : CardBound G (|E|+c*B^((n:ℝ)-2)) := by
    refine ⟨gf,?_⟩
    rw [Set.ncard_eq_toFinset_card _ gf]
    apply (signedCount T gf.toFinset smallLocus f μ (fun x hx ↦ goodSub (gf.mem_toFinset.mp hx))
      (fun x hx ↦ ((memT x).mp hx).1) ?_ ?_ ?_).trans (add_le_add le_rfl mass)
    · intro x hx on
      exact (memT x).mpr ⟨on,fun i ↦ ⟨(support x hx i).1,fun v ↦ ((support x hx i).2 v).trans
        (mul_le_mul_of_nonneg_right (by linarith) bp.le)⟩⟩
    · intro x hx
      have good := gf.mem_toFinset.mp hx
      have congruence : eval x F∈Q := good.1.2 ▸ Q.zero_mem
      rw [inside x (onGood good),indicator,ite_eq_left good.2]
      simp [integralCentered,congruence,μ]
    · intro x _
      rw [rep,indicator]
      by_cases keep : geomGrid O (φ ∘ x)
      · rw [ite_eq_left keep]
        have slack := mul_nonneg (sub_nonneg.mpr (unit x).2) mp
        change -μ ≤ W x*((if eval x F∈Q then 1 else 0)-μ)
        split <;> nlinarith [(unit x).1]
      · rw [ite_eq_right keep,mul_zero]; exact neg_nonpos.mpr mp
  have whole : CardBound Z ((|E|+c*B^((n:ℝ)-2))+d*B^((n:ℝ)-2)) :=
    (boundGood.union bad).subset (by
      intro x hx
      by_cases keep : geomGrid O (φ ∘ x)
      · exact Or.inl ⟨hx,keep⟩
      · exact Or.inr ⟨hx.1,hx.2,keep⟩)
  rw [zeroBox_integral_image]
  exact ⟨whole.1.image _,((Nat.cast_le.mpr (Set.ncard_image_le whole.1)).trans whole.2).trans_eq (by ring)⟩

end DimensionGrowth
