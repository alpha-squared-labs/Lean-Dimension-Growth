/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.Grid
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.IdealShifts

/-! Counting bad integral graph offsets at the same dyadic large prime.
The open test may have geometric coefficients and may vary with the
cubic, displacement and prime. -/

public noncomputable section
open MvPolynomial Module NumberField
open scoped Classical
namespace DimensionGrowth

/-- An integral offset of relative width A B reducing to one geometric
hypersurface costs one box coordinate. The constant is uniform over the
geometric equations of the specified degree, including translated tests. -/
theorem fourPolar_badOffsetCount (K : Type) [Field K] [NumberField K] (s d : ℕ) (A B : ℝ)
    (ao : 1≤A) (bo : 1≤B) (J : Ideal (𝓞 K)) [J.IsMaximal]
    (room : (2:ℝ)^finrank ℚ K*(A*B)<J.absNorm) :
    letI := Ideal.Quotient.field J
    ∀ (P : Poly (Alg (𝓞 K ⧸ J)) s), P≠0 → P.totalDegree≤d →
      ∀ T : Finset (Vec (𝓞 K) s), (∀ z∈T,∀ i,integralWidth (z i:K) (A*B)) →
      let red := (algebraMap (𝓞 K ⧸ J) (Alg (𝓞 K ⧸ J))).comp (Ideal.Quotient.mk J)
      ((T.filter (fun z ↦ eval (red ∘ z) P=0)).card:ℝ) ≤
        ((s:ℝ)*d*((3:ℝ)^finrank ℚ K*A)^(s-1))*B^(s-1) := by
  let _ := Ideal.Quotient.field J
  intro P nz deg T box ρ
  let Z := T.filter fun z ↦ eval (ρ ∘ z) P=0
  let scale := (3:ℝ)^finrank ℚ K*A
  have pos := one_le_mul_of_one_le_of_one_le ao bo
  have side : CardBound {x : 𝓞 K | integralWidth (x:K) (A*B)} (scale*B) := by
    simpa [scale,←mul_assoc,max_eq_right pos] using
      idealCosetWidth_card (⊤ : Ideal (𝓞 K)) top_ne_bot 0 (A*B) (zero_le_one.trans pos)
  let G := side.1.toFinset.image ρ
  let H := {x | eval x P=0} ∩ gridSet (fun _ ↦ G)
  have count : H.ncard≤s*(d*G.card^(s-1)) := (hypersurfaceGrid_card P nz (fun _ ↦ G)).trans <| calc
    _ ≤ ∑ _i : Fin s,d*G.card^(s-1) := Finset.sum_le_sum fun i _ ↦ by
      simp only [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
      exact Nat.mul_le_mul_right _ ((degreeOf_le_totalDegree ..).trans deg)
    _ = _ := by simp
  have finite : H.Finite := (Fintype.piFinset (fun _ : Fin s ↦ G)).finite_toSet.subset
    (fun x hx ↦ Fintype.mem_piFinset.mpr hx.2)
  have mapped : Set.MapsTo (fun z : Vec (𝓞 K) s ↦ ρ ∘ z) (Z:Set (Vec (𝓞 K) s)) H := by
    intro z hz
    obtain ⟨inside,on⟩ := Finset.mem_filter.mp hz
    exact ⟨on,fun i ↦ Finset.mem_image_of_mem ρ (side.1.mem_toFinset.mpr (box _ inside i))⟩
  have inj : Set.InjOn (fun z : Vec (𝓞 K) s ↦ ρ ∘ z) (Z:Set (Vec (𝓞 K) s)) := by
    intro x hx y hy eq
    funext i
    apply reduction_injective_on_coset (⊤ : Ideal (𝓞 K)) J 0 (zero_le_one.trans pos)
      (Ideal.isCoprime_iff_sup_eq.mpr (by simp)) (by simpa using room)
    · exact ⟨Submodule.mem_top,box x (Finset.mem_filter.mp hx).1 i⟩
    · exact ⟨Submodule.mem_top,box y (Finset.mem_filter.mp hy).1 i⟩
    · exact (algebraMap (𝓞 K ⧸ J) (Alg (𝓞 K ⧸ J))).injective (congrFun eq i)
  have rect : (G.card:ℝ)≤scale*B := (Nat.cast_le.mpr Finset.card_image_le).trans
    (by simpa only [←Set.ncard_eq_toFinset_card] using side.2)
  have lift := (Set.ncard_le_ncard_of_injOn _ mapped inj finite).trans count
  rw [Set.ncard_coe_finset] at lift
  have bound := (Nat.cast_le (α:=ℝ)).mpr lift
  push_cast at bound
  apply bound.trans
  calc
    _ ≤ (s:ℝ)*(d*(scale*B)^(s-1)) := by gcongr
    _ = _ := by rw [mul_pow];ring

/-- A hypersurface of exceptional offsets pays one extra power of B per exceptional slice. -/
theorem fourPolar_offsetBudget {α : Type*} (t : ℕ) (B : ℝ) (bo : 1≤B)
    (T : Finset α) (bad : α → Prop) [DecidablePred bad] (c e u v α₁ β : ℝ) (jump : β≤α₁+1)
    (up : 0≤u) (vp : 0≤v)
    (all : (T.card:ℝ)≤c*B^(t+1)) (few : ((T.filter bad).card:ℝ)≤e*B^t) :
    (∑ z∈T, if bad z then v*B^β else u*B^α₁) ≤
      (c*u+e*v)*B^(((t+1:ℕ):ℝ)+α₁) := by
  have bp := zero_lt_one.trans_le bo
  have ep : 0≤e := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans few) (pow_pos bp _)
  have gp := mul_nonneg up (Real.rpow_nonneg bp.le α₁)
  have sum : (∑ z∈T,if bad z then v*B^β else u*B^α₁) ≤
      (T.card:ℝ)*(u*B^α₁)+((T.filter bad).card:ℝ)*(v*B^β) := by
    calc
      _ ≤ ∑ z∈T,(u*B^α₁+(if bad z then v*B^β else 0)) := by
        apply Finset.sum_le_sum
        intro z _
        split_ifs <;> linarith
      _ = _ := by simp [Finset.sum_add_distrib,←Finset.sum_filter]
  apply sum.trans
  calc
    _ ≤ c*B^(t+1)*(u*B^α₁)+e*B^t*(v*B^β) := add_le_add
      (mul_le_mul_of_nonneg_right all gp)
      (mul_le_mul_of_nonneg_right few (mul_nonneg vp (Real.rpow_nonneg bp.le _)))
    _ = c*u*B^(((t+1:ℕ):ℝ)+α₁)+e*v*B^((t:ℝ)+β) := by
      rw [Real.rpow_add bp,Real.rpow_add bp,Real.rpow_natCast,Real.rpow_natCast];ring
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo (by push_cast;linarith))
        (mul_nonneg ep vp))


/-- A bad five-variable offset costs B^(11/5), an ordinary one B^(9/5).
A hypersurface of bad offsets therefore fits the required B^(s+9/5)
for the whole graph. Here there are s=t+1 frozen coordinates. -/
theorem fourPolar_smoothFive_offsetBudget {α : Type*} (t : ℕ) (B : ℝ) (bo : 1≤B)
    (T : Finset α) (bad : α → Prop) [DecidablePred bad] (c e u v : ℝ)
    (up : 0≤u) (vp : 0≤v)
    (all : (T.card:ℝ)≤c*B^(t+1)) (few : ((T.filter bad).card:ℝ)≤e*B^t) :
    (∑ z∈T, if bad z then v*B^(11/5:ℝ) else u*B^(9/5:ℝ)) ≤
      (c*u+e*v)*B^(((t+1:ℕ):ℝ)+9/5) := by
  exact fourPolar_offsetBudget t B bo T bad c e u v (9/5) (11/5) (by norm_num) up vp all few

end DimensionGrowth
