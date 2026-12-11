/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleDifference
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleZeroBox
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeAnnuli

/-! At the two fifth-scale primes, add back all reduced vertex shifts to
the off-vertex mean using the diagonal of the very same cutoff. -/
public noncomputable section
open Module NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem fifthScaleOpenBox_of_diagonal (K : Type) [Field K] [NumberField K] (n b : ℕ) (hn : 2≤n)
    (A U V : ℝ) (one : 1≤A) (up : 0≤U) (vp : 0≤V) :
    ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ I J : Ideal (𝓞 K), I∈primeDyad K (B^(4/5:ℝ)) →
      ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      let k := 𝓞 K ⧸ J
      ∀ [Fintype k] (F : Poly (𝓞 K) n), F.IsHomogeneous 3 → map (Ideal.Quotient.mk I) F≠0 →
        let G := map (Ideal.Quotient.mk J) F
        let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk J) ∘ x
        geoForm 3 G →
        (10≤effective G ∨ (10≤n ∧ ∀ h∈shiftPool (K:=K) n I B, red h∈vertex G → h=0)) →
        ∀ (H : Submodule (Alg k) (Vec (Alg k) n)) (O : Set (Vec (Alg k) n)), admissibleOpen H O b →
          let g := fun x ↦ (centered G {y | geomGrid O y} (red x)).re
          ∀ (W : Vec (𝓞 K) n → ℝ) (f : Vec (𝓞 K) n →₀ ℝ), (∀ x,0≤W x ∧ W x≤1) →
            (∀ x,f x=W x*g x) → (∀ x,(∀ i,integralWidth (x i:K) B) → f x=g x) →
            (∀ x∈f.support,∀ i,integralWidth (x i:K) (A*B)) →
            (∑ x∈f.support,(f x)^2) ≤ V*B^n/(J.absNorm:ℝ) →
            (∀ D : Finset (Vec (𝓞 K) n), (D : Set _) ⊆ shiftPool (K:=K) n I B →
              (∀ h∈D,red h∉vertex G) →
              (∑ h∈D,|finiteShiftPair f f h|)/(B^(1/5:ℝ))^n ≤ U*B^((n:ℝ)-16/5)) →
            CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨d,do',T₁,diff⟩ := fifthScaleDifference_inShiftPool K n basis A one
  obtain ⟨e,T₂,ep,recover⟩ := fifthScaleZeroBox_from_centered K n b hn A one
  obtain ⟨a,ao,vertices⟩ := vertexDisplacement_budget K n 1 le_rfl
  let M := U+a*V
  have mp : 0≤M := add_nonneg up (mul_nonneg (zero_le_one.trans ao) vp)
  refine ⟨Real.sqrt (d*M)+e,add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) ep,
    max (max T₁ T₂) (max 1 ((2:ℝ)^finrank ℚ K+1)),?_⟩
  intro B large I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro k _ F hom nz G red geo rank H O adm g W f unit rep inner support diag off
  obtain ⟨⟨first,last⟩,bo,room⟩ := (max_le_iff.trans (and_congr max_le_iff max_le_iff)).mp large
  have bp := zero_lt_one.trans_le bo
  have small' : I∈primeDyad K (B^(1-1/5:ℝ)) := by norm_num; exact small
  have big' : J∈primeDyad K (B^(1+1/5:ℝ)) := by norm_num; exact big
  obtain ⟨cop,lo,_,_,_,spacious⟩ := twoPrime_dyadic_scales (M:=1) bp small' big' apart (by linarith)
  let L := B^(1/5:ℝ)
  have lp : 0<L := Real.rpow_pos_of_pos bp _
  obtain ⟨D,_,pool,signed⟩ := diff B first I small
  let on (h : Vec (𝓞 K) n) := red h∈vertex G
  let Y := B^((n:ℝ)-16/5)
  have scale (s : ℕ) (ten : 10≤s) :
      a*(∑ x∈f.support,(f x)^2)/L^s≤a*V*Y := by
    have h := vertexDiagonal_exponent (n:=n) (s:=s) (θ:=1/5) bo big'.2.2.1
      (by
        have h : (10:ℝ)≤s := by exact_mod_cast ten
        linarith)
    have exp : (n:ℝ)-3-1/5=(n:ℝ)-16/5 := by ring
    rw [exp] at h
    calc
      _ ≤ a*(V*B^n/(J.absNorm:ℝ))/L^s := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left diag (zero_le_one.trans ao)) (pow_nonneg lp.le _)
      _ = a*V*(B^n/((J.absNorm:ℝ)*L^s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (mul_nonneg (zero_le_one.trans ao) vp)
  have diagonal : (∑ h∈D.filter on,|finiteShiftPair f f h|)/L^n≤a*V*Y := by
    rcases rank with many|⟨ten,only⟩
    · have step := (vertices I J small.1 cop B L bo (Real.one_le_rpow bo (by norm_num)) lo spacious D G f
          (fun h hh i ↦ ⟨(pool hh).1 i,by simpa only [one_mul] using
            (show integralWidth (h i:K) B from ⟨(pool hh).2.1 i,(pool hh).2.2 i⟩)⟩)).2
      exact step.trans (scale _ many)
    · have sub : D.filter on ⊆ ({0} : Finset _) := fun h hh ↦
          Finset.mem_singleton.mpr (only h (pool (Finset.mem_filter.mp hh).1) (Finset.mem_filter.mp hh).2)
      apply le_trans _ (scale n ten)
      apply div_le_div_of_nonneg_right _ (pow_nonneg lp.le _)
      calc
        _ ≤ ∑ h∈({0} : Finset (Vec (𝓞 K) n)),|finiteShiftPair f f h| :=
          Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ ↦ abs_nonneg _
        _ ≤ ∑ x∈f.support,(f x)^2 := by simpa only [Finset.sum_singleton,finiteShiftPair] using correlation_le_diagonal f 0
        _ ≤ _ := le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ao
  have ordinary := off (D.filter (fun h ↦ ¬on h)) (fun _ hh ↦ pool (Finset.mem_filter.mp hh).1)
    (fun _ hh ↦ (Finset.mem_filter.mp hh).2)
  have total : (∑ h∈D,|finiteShiftPair f f h|)/L^n≤M*Y := by
    rw [←Finset.sum_filter_add_sum_filter_not D on (fun h ↦ |finiteShiftPair f f h|),add_div]
    exact (add_le_add diagonal ordinary).trans_eq (by dsimp only [M,Y]; ring)
  have deg := (hom.map (Ideal.Quotient.mk I)).totalDegree_le
  have bound := fifthScaleDifference_count (η:=0) bp (zero_le_one.trans do') mp (signed F f nz deg support)
    (by simpa only [finiteShiftPair,L,M,Y,mul_zero,add_zero] using total)
  apply (recover B last I J small big F H O nz deg geo adm W f unit rep inner support).weaken
  rw [add_mul]
  exact add_le_add (by simpa only [add_zero] using bound) le_rfl

end DimensionGrowth
