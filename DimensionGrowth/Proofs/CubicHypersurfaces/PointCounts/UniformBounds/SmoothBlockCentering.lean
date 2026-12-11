/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleZeroBox
import all DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleZeroBox

/-! Recover the complete original integral zero box from one signed
small-prime sum, throughout both count using smooth cubic slices dyadic prime windows. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The small-prime congruence support may be enlarged by a fixed amount
so that the packing estimate applies throughout its whole dyadic window. -/
theorem smoothBlock_centeringMean (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) (hA : 1≤A) :
    ∃ C > (0:ℝ), ∀ B ≥ (1:ℝ), ∀ θ ≥ (0:ℝ), ∀ (P Q : Ideal (𝓞 K)), P∈primeDyad K (B^(1-θ)) →
      Q∈primeDyad K (B^(1+θ)) → ∀ F : Poly (𝓞 K) n, map (Ideal.Quotient.mk P) F≠0 →
      (map (Ideal.Quotient.mk P) F).totalDegree≤3 → ∃ T : Finset (Vec (𝓞 K) n),
        (∀ x, x∈T ↔ eval x F∈P ∧ ∀ i, integralWidth (x i:K) ((A+2)*B)) ∧
        (T.card:ℝ)*(Q.absNorm:ℝ)⁻¹ ≤ C*B^((n:ℝ)-2) := by
  let D := (3:ℝ)^finrank ℚ K*(A+2)
  have dp : 0<D := mul_pos (by positivity) (by linarith)
  refine ⟨3*D^n,by positivity,?_⟩
  intro B one θ θpos P Q small big F nz deg
  let : P.IsMaximal := small.2.1.isMaximal small.1
  have bp := zero_lt_one.trans_le one
  have pp : 0<(P.absNorm:ℝ) := (Real.rpow_pos_of_pos bp _).trans_le small.2.2.1
  have qp : 0<(Q.absNorm:ℝ) := (Real.rpow_pos_of_pos bp _).trans_le big.2.2.1
  have room : (P.absNorm:ℝ)≤(A+2)*B := calc
    _ ≤ 2*B^(1-θ) := small.2.2.2
    _ ≤ 2*B := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le one (by linarith : (1-θ:ℝ)≤1)).trans_eq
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
    _ = B^(1-θ)*B^(1+θ) := by rw [←Real.rpow_add bp,show (1-θ)+(1+θ)=2 by ring]
    _ ≤ _ := mul_le_mul small.2.2.1 big.2.2.1 (Real.rpow_nonneg bp.le _) pp.le
  calc
    _ ≤ (3*(D*B)^n/(P.absNorm:ℝ))*(Q.absNorm:ℝ)⁻¹ := mul_le_mul_of_nonneg_right card (inv_nonneg.mpr qp.le)
    _ = (3*D^n)*B^n/((P.absNorm:ℝ)*Q.absNorm) := by rw [mul_pow]; ring
    _ ≤ (3*D^n)*B^n/B^(2:ℝ) := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos bp _) product
    _ = _ := by rw [Real.rpow_sub bp,Real.rpow_natCast]; ring

/-- Recovery on an original box with prescribed exceptional representatives.
The cutoff has unit weight on the retained points of the box. -/
theorem smoothBlock_zeroBox_from_centeredExcept_zeros (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) (hA : 1≤A) :
    ∃ C > (0:ℝ), ∀ B ≥ (1:ℝ), ∀ θ ≥ (0:ℝ), ∀ (P Q : Ideal (𝓞 K)),
      P∈primeDyad K (B^(1-θ)) → Q∈primeDyad K (B^(1+θ)) → ∀ F : Poly (𝓞 K) n,
      map (Ideal.Quotient.mk P) F≠0 → (map (Ideal.Quotient.mk P) F).totalDegree≤3 →
      ∀ (bad : Set (Vec (𝓞 K) n)) (D : ℝ), CardBound {x | (∀ i, integralWidth (x i:K) B) ∧ x∈bad} D →
      ∀ (W : Vec (𝓞 K) n→ℝ) (f : Vec (𝓞 K) n→₀ℝ), (∀ x,0≤W x ∧ W x≤1) →
      (∀ x, f x=W x*integralCentered F Q x) →
      (∀ x, (∀ i,integralWidth (x i:K) B) → eval x F=0 → x∉bad → W x=1) →
      (∀ x∈f.support, ∀ i,integralWidth (x i:K) (A*B)) →
      let S := {x : Vec (𝓞 K) n | eval x F∈P}
      let E := ∑ x∈f.support,S.indicator (fun y ↦ f y) x
      CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (|E|+C*B^((n:ℝ)-2)+D) := by
  obtain ⟨c,cp,mean⟩ := smoothBlock_centeringMean K n A hA
  refine ⟨c,cp,?_⟩
  intro B one θ pos P Q small big F nz deg bad D dropped W f unit val major outer S E
  obtain ⟨T,memT,mass⟩ := mean B one θ pos P Q small big F nz deg
  let Z := {x : Vec (𝓞 K) n | (fun i ↦ (x i:K))∈integralBox K n B ∧ eval x F=0 ∧ x∉bad}
  let μ := (Q.absNorm:ℝ)⁻¹
  have mp : 0≤μ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have wid {x : Vec (𝓞 K) n} (hx : x∈Z) (i) : integralWidth (x i:K) B := ⟨hx.1.1 i,hx.1.2 i⟩
  have wider : B≤(A+2)*B := le_mul_of_one_le_left (zero_le_one.trans one) (by linarith)
  have sub : Z⊆(T:Set _) := fun x hx ↦ (memT x).mpr ⟨hx.2.1 ▸ P.zero_mem,
    fun i ↦ ⟨(wid hx i).1,fun v ↦ ((wid hx i).2 v).trans wider⟩⟩
  let finite := T.finite_toSet.subset sub
  have count : CardBound Z (|E|+c*B^((n:ℝ)-2)) := by
    refine ⟨finite,?_⟩
    rw [Set.ncard_eq_toFinset_card _ finite]
    apply (signedCount T finite.toFinset S f μ (fun x hx ↦ sub (finite.mem_toFinset.mp hx)) (fun x hx ↦ ((memT x).mp hx).1)
      (fun x hx small ↦ (memT x).mpr ⟨small,fun i ↦ ⟨(outer x hx i).1,fun v ↦ ((outer x hx i).2 v).trans
        (mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans one))⟩⟩) ?_ ?_).trans (add_le_add_right mass _)
    · intro x hx
      have inZ := finite.mem_toFinset.mp hx
      rw [val,major x (wid inZ) inZ.2.1 inZ.2.2,one_mul]
      simp only [integralCentered,inZ.2.1,Submodule.zero_mem,ite_true,μ]
    · intro x _
      rw [val,integralCentered]
      by_cases hit : eval x F∈Q <;> simp only [hit,ite_true,ite_false,zero_sub]
      · change -μ≤W x*(1-μ)
        nlinarith [mul_le_mul_of_nonneg_right (unit x).2 mp,(unit x).1]
      · change -μ≤W x*(-μ)
        nlinarith [mul_le_mul_of_nonneg_right (unit x).2 mp]
  have whole := (count.union dropped).subset (show {x : Vec (𝓞 K) n | (fun i ↦ (x i:K))∈integralBox K n B ∧ eval x F=0} ⊆ _ from by
    intro x hx
    by_cases miss : x∈bad
    · exact Or.inr ⟨fun i ↦ ⟨hx.1.1 i,hx.1.2 i⟩,miss⟩
    · exact Or.inl ⟨hx.1,hx.2,miss⟩)
  rw [zeroBox_integral_image]
  exact ⟨whole.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le whole.1)).trans whole.2⟩

theorem smoothBlock_zeroBox_from_centeredExcept (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) (hA : 1≤A) :
    ∃ C > (0:ℝ), ∀ B ≥ (1:ℝ), ∀ θ ≥ (0:ℝ), ∀ (P Q : Ideal (𝓞 K)),
      P∈primeDyad K (B^(1-θ)) → Q∈primeDyad K (B^(1+θ)) → ∀ F : Poly (𝓞 K) n,
      map (Ideal.Quotient.mk P) F≠0 → (map (Ideal.Quotient.mk P) F).totalDegree≤3 →
      ∀ (bad : Set (Vec (𝓞 K) n)) (D : ℝ), CardBound {x | (∀ i, integralWidth (x i:K) B) ∧ x∈bad} D →
      ∀ (W : Vec (𝓞 K) n→ℝ) (f : Vec (𝓞 K) n→₀ℝ), (∀ x,0≤W x ∧ W x≤1) →
      (∀ x, f x=W x*integralCentered F Q x) →
      (∀ x, (∀ i,integralWidth (x i:K) B) → x∉bad → W x=1) →
      (∀ x∈f.support, ∀ i,integralWidth (x i:K) (A*B)) →
      let S := {x : Vec (𝓞 K) n | eval x F∈P}
      let E := ∑ x∈f.support,S.indicator (fun y ↦ f y) x
      CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (|E|+C*B^((n:ℝ)-2)+D) := by
  obtain ⟨c,cp,bound⟩ := smoothBlock_zeroBox_from_centeredExcept_zeros K n A hA
  refine ⟨c,cp,?_⟩
  intro B one θ pos P Q small big F nz deg bad D dropped W f unit val major outer
  exact bound B one θ pos P Q small big F nz deg bad D dropped W f unit val
    (fun x box _ keep ↦ major x box keep) outer

/-- Every integral zero in the original box gets weight one. Completing
the centered sum costs only the small-prime mean, without any deletions. -/
theorem smoothBlock_zeroBox_from_centered (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) (hA : 1≤A) :
    ∃ C > (0:ℝ), ∀ B ≥ (1:ℝ), ∀ θ ≥ (0:ℝ), ∀ (P Q : Ideal (𝓞 K)),
      P∈primeDyad K (B^(1-θ)) → Q∈primeDyad K (B^(1+θ)) → ∀ F : Poly (𝓞 K) n,
      map (Ideal.Quotient.mk P) F≠0 → (map (Ideal.Quotient.mk P) F).totalDegree≤3 →
      ∀ (W : Vec (𝓞 K) n→ℝ) (f : Vec (𝓞 K) n→₀ℝ), (∀ x,0≤W x ∧ W x≤1) →
      (∀ x, f x=W x*integralCentered F Q x) →
      (∀ x, (∀ i,integralWidth (x i:K) B) → W x=1) →
      (∀ x∈f.support, ∀ i,integralWidth (x i:K) (A*B)) →
      let S := {x : Vec (𝓞 K) n | eval x F∈P}
      let E := ∑ x∈f.support,S.indicator (fun y ↦ f y) x
      CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (|E|+C*B^((n:ℝ)-2)) := by
  obtain ⟨C,cp,applyBox⟩ := smoothBlock_zeroBox_from_centeredExcept K n A hA
  refine ⟨C,cp,?_⟩
  intro B one θ pos P Q small big F nz deg W f unit val major outer
  have empty : CardBound {x : Vec (𝓞 K) n | (∀ i, integralWidth (x i:K) B) ∧ x∈(∅ : Set _)} 0 := by
    simp [CardBound]
  simpa only [add_zero] using applyBox B one θ pos P Q small big F nz deg ∅ 0 empty W f unit val
    (fun x hx _ ↦ major x hx) outer

end DimensionGrowth
