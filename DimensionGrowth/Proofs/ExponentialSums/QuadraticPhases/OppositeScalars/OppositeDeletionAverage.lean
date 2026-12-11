/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeDeletionError

/-! Averaging the physical deletion error over the actual shift set,
with a low-Hessian stratum saving one full power of the box size. -/

public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

private theorem deletionBudget {α : Type*} {n j : ℕ} (hn : j≤n) (two : 2≤n) {θ σ : ℝ} (window : θ*j=1) (largePrime : 1≤σ) {B q c a : ℝ}
    (one : 1≤B) (dyad : B^σ≤q) (cp : 0≤c)
    (D : Finset α) (rank : α → ℕ) (err : α → ℝ)
    (each : ∀ h∈D, err h≤c*(B^(n-1)/q+B^(n-1)/q^2) ∧
      (3≤rank h → err h≤c*(B^(n-2)/q+B^(n-1)/q^2))) :
    let L := B^θ
    (D.card:ℝ)≤a*L^n → ((D.filter (fun h ↦ rank h≤2)).card:ℝ)≤a*L^(n-j) →
    (∑ h∈D,err h)/L^n ≤ 4*c*a*B^((n:ℝ)-2-σ) := by
  intro L total few
  let E := (n:ℝ)-2-σ
  have bp := zero_lt_one.trans_le one
  have lp : 0<L := Real.rpow_pos_of_pos bp _
  have base : 0<B^σ := Real.rpow_pos_of_pos bp _
  have quotient (j k : ℕ) : B^j/q^k ≤ B^((j:ℝ)-σ*k) := by
    rw [Real.rpow_sub bp,Real.rpow_natCast,Real.rpow_mul_natCast bp.le]
    exact div_le_div_of_nonneg_left (pow_nonneg bp.le _) (pow_pos base _) (pow_le_pow_left₀ base.le dyad _)
  have sizes (d : ℕ) (hd : d≤2) : B^(n-d)/q+B^(n-1)/q^2 ≤ 2*B^((n:ℝ)-d-σ) := by
    have first := quotient (n-d) 1
    have second := quotient (n-1) 2
    simp only [pow_one,Nat.cast_one,mul_one,Nat.cast_sub (by omega : d≤n)] at first
    simp only [Nat.cast_sub (by omega : 1≤n),Nat.cast_one,Nat.cast_ofNat] at second
    have d' : (d:ℝ)≤2 := by exact_mod_cast hd
    have expo : (n:ℝ)-1-σ*2≤(n:ℝ)-d-σ := by linarith
    exact (add_le_add first (second.trans (Real.rpow_le_rpow_of_exponent_le one expo))).trans_eq (by ring)
  let low := D.filter (fun h ↦ rank h≤2)
  let high := D.filter (fun h ↦ ¬rank h≤2)
  have sumBound (T : Finset α) (k r : ℝ) (kp : 0≤k) (num : (T.card:ℝ)≤r)
      (point : ∀ h∈T, err h≤k) : (∑ h∈T,err h) ≤ r*k := calc
    _ ≤ ∑ _h∈T,k := Finset.sum_le_sum point
    _ = (T.card:ℝ)*k := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right num kp
  have sm : (∑ h∈low,err h) ≤ (a*L^(n-j))*(c*(2*B^(E+1))) := by
    apply sumBound _ _ _ (by positivity) few
    intro h hit
    have b := (each h (Finset.mem_filter.mp hit).1).1.trans (mul_le_mul_of_nonneg_left (sizes 1 (by decide)) cp)
    simpa only [Nat.cast_one,show (n:ℝ)-1-σ=E+1 by dsimp [E];ring] using b
  have lg : (∑ h∈high,err h) ≤ (a*L^n)*(c*(2*B^E)) := by
    apply sumBound _ _ _ (by positivity) ((Nat.cast_le.mpr (Finset.card_filter_le ..)).trans total)
    intro h hit
    obtain ⟨inD,large⟩ := Finset.mem_filter.mp hit
    have b := ((each h inD).2 (by omega)).trans (mul_le_mul_of_nonneg_left (sizes 2 (by decide)) cp)
    simpa only [Nat.cast_ofNat,show (n:ℝ)-2-σ=E from rfl] using b
  have powers : L^(n-j)*B=L^n := by
    have full : L^j=B := by
      change (B^θ)^j=B
      rw [←Real.rpow_mul_natCast bp.le,window,Real.rpow_one]
    rw [←full,←pow_add,Nat.sub_add_cancel hn]
  apply (div_le_iff₀ (pow_pos lp _)).mpr
  rw [←Finset.sum_filter_add_sum_filter_not D (fun h ↦ rank h≤2) err]
  apply (add_le_add sm lg).trans_eq
  rw [Real.rpow_add_one bp.ne']
  change _ = 4*c*a*B^E*L^n
  linear_combination 2*a*c*B^E*powers

theorem oppositeDeleted_averageAt (θ σ : ℝ) (j : ℕ) (window : θ*j=1) (largePrime : 1<σ) (K : Type) [Field K] [NumberField K] (n b : ℕ) (hn : j≤n) (two : 2≤n)
    (A a : ℝ) (hA : 1≤A) (ap : 0≤a) : ∃ C B₀ : ℝ, 0≤C ∧ ∀ B ≥ B₀,
      ∀ (Q : Ideal (𝓞 K)) (big : Q∈primeDyad K (B^σ)),
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ [Fintype (𝓞 K ⧸ Q)] (F : Poly (𝓞 K ⧸ Q) n), F.IsHomogeneous 3 →
      ∀ (H : Submodule (Alg (𝓞 K ⧸ Q)) (Vec (Alg (𝓞 K ⧸ Q)) n)) (O : Set (Vec (Alg (𝓞 K ⧸ Q)) n)),
        admissibleOpen H O b → ∀ (D : Finset (Vec (𝓞 K) n)) (W : Vec (𝓞 K) n → Vec (𝓞 K) n → ℂ),
        (∀ h∈D, (Function.support (W h)).Finite ∧ (∀ x, ‖W h x‖≤1) ∧
          ∀ x, W h x≠0 → ∀ i, integralWidth (x i:K) (A*B) ∧ integralWidth ((x+h) i:K) (A*B)) →
        let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk Q) ∘ x
        let S := {x | geomGrid O x}
        let rank := fun h ↦ (hessian (geometric F) (extendVec (algebraMap (𝓞 K ⧸ Q) (Alg (𝓞 K ⧸ Q))) (red h))).rank
        let L := B^θ
        (D.card:ℝ) ≤ a*L^n → ((D.filter (fun h ↦ rank h≤2)).card:ℝ) ≤ a*L^(n-j) →
          (∑ h∈D, ‖∑' x : Vec (𝓞 K) n, W h x*(if appendMask S (red h) (red x)
            then 0 else (oppositePhysicalKernel F (red h) (red x):ℂ))‖)/L^n ≤ C*B^((n:ℝ)-2-σ) := by
  obtain ⟨c,B₁,cp,physical⟩ := oppositeDeleted_physicalAt σ largePrime K n b two A hA
  refine ⟨4*c*a,max 1 B₁,by positivity,?_⟩
  intro B high Q big
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ F hom H O adm D W bounds red S rank L total few
  apply deletionBudget hn two window largePrime.le ((le_max_left ..).trans high) big.2.2.1 cp D rank _ _ total few
  intro h hit
  obtain ⟨finite,unit,support⟩ := bounds h hit
  exact physical B ((le_max_right ..).trans high) Q big F hom H O adm h (W h) finite unit support

theorem oppositeDeleted_average (K : Type) [Field K] [NumberField K] (n b : ℕ) (hn : 5≤n)
    (A a : ℝ) (hA : 1≤A) (ap : 0≤a) : ∃ C B₀ : ℝ, 0≤C ∧ ∀ B ≥ B₀,
      ∀ (Q : Ideal (𝓞 K)) (big : Q∈primeDyad K (B^(6/5:ℝ))),
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ [Fintype (𝓞 K ⧸ Q)] (F : Poly (𝓞 K ⧸ Q) n), F.IsHomogeneous 3 →
      ∀ (H : Submodule (Alg (𝓞 K ⧸ Q)) (Vec (Alg (𝓞 K ⧸ Q)) n)) (O : Set (Vec (Alg (𝓞 K ⧸ Q)) n)),
        admissibleOpen H O b → ∀ (D : Finset (Vec (𝓞 K) n)) (W : Vec (𝓞 K) n → Vec (𝓞 K) n → ℂ),
        (∀ h∈D, (Function.support (W h)).Finite ∧ (∀ x, ‖W h x‖≤1) ∧
          ∀ x, W h x≠0 → ∀ i, integralWidth (x i:K) (A*B) ∧ integralWidth ((x+h) i:K) (A*B)) →
        let red := fun x : Vec (𝓞 K) n ↦ (Ideal.Quotient.mk Q) ∘ x
        let S := {x | geomGrid O x}
        let rank := fun h ↦ (hessian (geometric F) (extendVec (algebraMap (𝓞 K ⧸ Q) (Alg (𝓞 K ⧸ Q))) (red h))).rank
        let L := B^(1/5:ℝ)
        (D.card:ℝ) ≤ a*L^n → ((D.filter (fun h ↦ rank h≤2)).card:ℝ) ≤ a*L^(n-5) →
          (∑ h∈D, ‖∑' x : Vec (𝓞 K) n, W h x*(if appendMask S (red h) (red x)
            then 0 else (oppositePhysicalKernel F (red h) (red x):ℂ))‖)/L^n ≤ C*B^((n:ℝ)-16/5) :=
  by
  simpa only [show ∀ x : ℝ,x-2-6/5=x-16/5 from fun _ ↦ by ring] using
    oppositeDeleted_averageAt (1/5) (6/5) 5 (by norm_num) (by norm_num) K n b hn (by omega) A a hA ap

end DimensionGrowth
