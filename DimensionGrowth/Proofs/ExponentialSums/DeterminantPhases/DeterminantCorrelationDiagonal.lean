/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCorrelationBudget
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftPrime
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFibreDifferences
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarDiagonal

/-! At the quarter scale the nonvertex rows control their own diagonal.
Unrestricted differencing uses the same finite shift set as the
small-prime sieve. The centered indicator also controls its second
moment by its signed first moment and the uniform density term. -/

public noncomputable section
open Module NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem unrestrictedBoxShiftMoment (difference : Claim.finiteTwoPrimeDifference)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (M : ℝ) (mo : 1 ≤ M) :
    ∃ k > (0:ℝ), ∀ (B L : ℝ), 1 ≤ B → 0 < L →
      ∀ H : Finset (Vec (𝓞 K) n), H.Nonempty → L^n ≤ (2:ℝ)^n*H.card →
        (∀ u ∈ H, u ∈ physicalShiftBox K n (M*B)) →
      ∀ f : Vec (𝓞 K) n →₀ ℝ, (∀ x ∈ f.support, x ∈ physicalShiftBox K n (M*B)) →
        let D := H.biUnion fun u ↦ H.image (fun v ↦ u-v)
        |∑ x ∈ f.support,f x|^2 ≤ k*B^n*((∑ h ∈ D,|finiteShiftPair f f h|)/L^n) := by
  let U := (2:ℝ)^finrank ℚ K*M
  let c := ((3:ℝ)^finrank ℚ K*U)^n
  have uo : 1 ≤ U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) mo
  have cp : 0 < c := pow_pos (mul_pos (by positivity) (zero_lt_one.trans_le uo)) _
  refine ⟨2^n*c,mul_pos (by positivity) cp,?_⟩
  intro B L bo lp H inhabited size widths f support D
  let occ := {x : Vec (𝓞 K) n | ∃ u ∈ H, x+u ∈ f.support}
  let T := ∑ h ∈ D, |finiteShiftPair f f h|
  let E := ∑ x ∈ f.support, f x
  have cs : (H.card:ℝ)*|E|^2 ≤ (occ.ncard:ℝ)*T := by
    have h := difference K n ⊤ f H 0 inhabited (fun _ _ _ ↦ Submodule.mem_top)
    simpa only [map_zero,Ideal.zero_mem,Set.ofPred_true,Set.indicator_univ,Set.mem_univ,true_and,
      occ,T,E,D,finiteShiftPair] using h
  have cover : occ ⊆ physicalShiftBox K n (U*B) := by
    rintro x ⟨u,hu,trans⟩
    let cast (z : Vec (𝓞 K) n) := fun i ↦ (z i:K)
    have inside := integralDifference_mem (zero_le_one.trans (one_le_mul_of_one_le_of_one_le mo bo))
      (show cast (x+u) ∈ integralBox K n (M*B) from support _ trans) (show cast u ∈ _ from widths u hu)
    have sub : cast (x+u)-cast u=cast x := by
      funext i
      change ((x i+u i:𝓞 K):K)-(u i:K)=(x i:K)
      push_cast
      abel
    change cast x ∈ integralBox K n (U*B)
    simpa only [sub,U,mul_assoc] using inside
  have box := physicalShiftBox_bound K n (one_le_mul_of_one_le_of_one_le uo bo)
  have count : (occ.ncard:ℝ) ≤ c*B^n := ((Nat.cast_le.mpr (Set.ncard_le_ncard cover box.1)).trans box.2).trans_eq
    (by dsimp only [c]; rw [←mul_assoc,mul_pow])
  change |E|^2 ≤ (2^n*c)*B^n*(T/L^n)
  rw [←mul_div_assoc,le_div_iff₀ (pow_pos lp _)]
  calc
    _ ≤ |E|^2*((2:ℝ)^n*H.card) := mul_le_mul_of_nonneg_left size (sq_nonneg _)
    _ = 2^n*((H.card:ℝ)*|E|^2) := by ring
    _ ≤ 2^n*((c*B^n)*T) := mul_le_mul_of_nonneg_left
      (cs.trans (mul_le_mul_of_nonneg_right count (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)))) (by positivity)
    _ = _ := by ring

theorem unitCutoff_diagonalFirstMomentAt (K : Type) [Field K] [NumberField K] (n : ℕ) (M : ℝ) (mo : 1 ≤ M) (α : ℝ) (apos : 0≤α) :
    ∃ d ≥ (0:ℝ), ∀ B ≥ (1:ℝ), ∀ Q ∈ primeDyad K (B^α),
      ∀ (F : Poly (𝓞 K) n) (W : Vec (𝓞 K) n → ℝ) (f : Vec (𝓞 K) n →₀ ℝ),
        (∀ x, 0 ≤ W x ∧ W x ≤ 1) → (∀ x, f x=W x*integralCentered F Q x) →
        (∀ x ∈ f.support, x ∈ physicalShiftBox K n (M*B)) →
        (∑ x ∈ f.support,(f x)^2) ≤ |∑ x ∈ f.support,f x| + d*B^((n:ℝ)-α) := by
  let c := ((3:ℝ)^finrank ℚ K*M)^n
  have cp : 0 ≤ c := pow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans mo)) _
  refine ⟨2*c,mul_nonneg (by norm_num) cp,?_⟩
  intro B bo Q large F W f unit rep support
  have bp := zero_lt_one.trans_le bo
  let μ := (Q.absNorm:ℝ)⁻¹
  have mp : 0 ≤ μ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have subunit : μ ≤ 1 := inv_le_one_of_one_le₀ ((Real.one_le_rpow bo apos).trans large.2.2.1)
  have each (x) : (f x)^2 ≤ f x+2*μ := by
    have ⟨lo,hi⟩ := unit x
    rw [rep]
    change (W x*((if eval x F∈Q then 1 else 0)-μ))^2 ≤ W x*((if eval x F∈Q then 1 else 0)-μ)+2*μ
    by_cases on : eval x F∈Q
    · simp only [on,ite_true]
      have a := mul_nonneg lo (sub_nonneg.mpr subunit)
      have b : W x*(1-μ) ≤ 1 :=
        (mul_le_of_le_one_left (sub_nonneg.mpr subunit) hi).trans (by linarith)
      nlinarith [mul_nonneg a (sub_nonneg.mpr b)]
    · simp only [on,ite_false,zero_sub,mul_neg,neg_sq]
      have bound := mul_le_of_le_one_left mp hi
      have pos := mul_nonneg lo mp
      nlinarith [mul_nonneg pos (sub_nonneg.mpr (bound.trans subunit))]
  have box := physicalShiftBox_bound K n (one_le_mul_of_one_le_of_one_le mo bo)
  have cards := Set.ncard_le_ncard
    (show (f.support:Set _) ⊆ physicalShiftBox K n (M*B) from fun x hx ↦ support x hx) box.1
  rw [Set.ncard_coe_finset] at cards
  have count : (f.support.card:ℝ) ≤ c*B^n := ((Nat.cast_le.mpr cards).trans box.2).trans_eq
    (by dsimp only [c]; rw [←mul_assoc,mul_pow])
  have density : μ*f.support.card ≤ c*B^((n:ℝ)-α) := calc
    _ ≤ (B^α)⁻¹*(c*B^n) := mul_le_mul (inv_anti₀ (Real.rpow_pos_of_pos bp _) large.2.2.1)
      count (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [Real.rpow_sub bp,Real.rpow_natCast]; ring
  calc
    _ ≤ ∑ x ∈ f.support,(f x+2*μ) := Finset.sum_le_sum (fun x _ ↦ each x)
    _ = (∑ x ∈ f.support,f x)+2*(μ*f.support.card) := by simp [Finset.sum_add_distrib]; ring
    _ ≤ _ := by linarith [le_abs_self (∑ x ∈ f.support,f x)]

theorem unitCutoff_diagonalFirstMoment (K : Type) [Field K] [NumberField K] (n : ℕ) (M : ℝ) (mo : 1 ≤ M) :
    ∃ d ≥ (0:ℝ), ∀ B ≥ (1:ℝ), ∀ Q ∈ primeDyad K (B^(5/4:ℝ)),
      ∀ (F : Poly (𝓞 K) n) (W : Vec (𝓞 K) n → ℝ) (f : Vec (𝓞 K) n →₀ ℝ),
        (∀ x, 0 ≤ W x ∧ W x ≤ 1) → (∀ x, f x=W x*integralCentered F Q x) →
        (∀ x ∈ f.support, x ∈ physicalShiftBox K n (M*B)) →
        (∑ x ∈ f.support,(f x)^2) ≤ |∑ x ∈ f.support,f x| + d*B^((n:ℝ)-5/4) :=
  unitCutoff_diagonalFirstMomentAt K n M mo (5/4) (by norm_num)

/-- The same shift set controls the unrestricted first moment and the
small-prime sieve. An effective rank of at least two reciprocal scales
pays for the vertex differences in every ambient dimension. -/
theorem tableScale_absorb (n : ℕ) (θ : ℝ) (scale : θ≤1) (a v k d : ℝ) (ap : 0 ≤ a) (vp : 0 ≤ v)
    (kp : 0 ≤ k) (dp : 0 ≤ d) :
    ∃ c ≥ (0:ℝ), ∀ B ≥ (1:ℝ), ∀ s : ℕ, 2≤θ*(s:ℝ) → ∀ E D V : ℝ, 0 ≤ D →
      let L := B^θ
      let W := B^((n:ℝ)-(1+θ))
      let Y := B^((n:ℝ)-3-θ)
      D ≤ E+d*W → E^2 ≤ k*B^n*V → V ≤ a*Y+v*D/L^s →
      D ≤ c*W ∧ V ≤ c*Y := by
  let u := max 1 (k*(a+v*d)+k*v)
  let c := max (u+d) (a+v*(u+d))
  have up : 0 ≤ u := zero_le_one.trans (le_max_left ..)
  refine ⟨c,(add_nonneg up dp).trans (le_max_left ..),?_⟩
  intro B bo s rank E D V dpos L W Y second first cor
  have bp := zero_lt_one.trans_le bo
  have wp : 0 < W := Real.rpow_pos_of_pos bp _
  have yp : 0 ≤ Y := Real.rpow_nonneg bp.le _
  have lp : 0 < L := Real.rpow_pos_of_pos bp _
  have powL : L^s=B^(θ*(s:ℝ)) := by
    exact (Real.rpow_mul_natCast bp.le θ s).symm
  have lower : B^n/L^s ≤ W := by
    rw [powL,←Real.rpow_natCast B n,←Real.rpow_sub bp]
    exact Real.rpow_le_rpow_of_exponent_le bo (by linarith)
  have main : B^n*Y ≤ W^2 := by
    dsimp only [Y,W]
    rw [←Real.rpow_natCast B n,←Real.rpow_add bp,←Real.rpow_mul_natCast bp.le]
    exact Real.rpow_le_rpow_of_exponent_le bo (by push_cast; linarith)
  have paid : W/L^s ≤ Y := by
    dsimp only [W,Y]; rw [powL,←Real.rpow_sub bp]
    exact Real.rpow_le_rpow_of_exponent_le bo (by linarith)
  have q : E^2 ≤ (k*(a+v*d))*W^2+(k*v)*W*E := calc
    _ ≤ k*B^n*(a*Y+v*D/L^s) := first.trans (mul_le_mul_of_nonneg_left cor (mul_nonneg kp (pow_nonneg bp.le _)))
    _ = (k*a)*(B^n*Y)+(k*v)*(B^n/L^s)*D := by ring
    _ ≤ (k*a)*W^2+((k*v)*W)*(E+d*W) := add_le_add (mul_le_mul_of_nonneg_left main (mul_nonneg kp ap))
      (mul_le_mul (mul_le_mul_of_nonneg_left lower (mul_nonneg kp vp)) second dpos (mul_nonneg (mul_nonneg kp vp) wp.le))
    _ = _ := by ring
  have cap : E ≤ u*W := absorb_firstMoment wp (mul_nonneg kp (add_nonneg ap (mul_nonneg vp dp))) q
  have diag : D ≤ (u+d)*W := second.trans ((add_le_add cap le_rfl).trans_eq (by ring))
  refine ⟨diag.trans (mul_le_mul_of_nonneg_right (le_max_left ..) wp.le),?_⟩
  have mass : v*D/L^s ≤ v*(u+d)*Y := calc
    _ ≤ v*((u+d)*W)/L^s := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left diag vp) (pow_nonneg lp.le _)
    _ = v*(u+d)*(W/L^s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left paid (mul_nonneg vp (add_nonneg up dp))
  exact (cor.trans (add_le_add le_rfl mass)).trans <| (by rw [←add_mul]; exact mul_le_mul_of_nonneg_right (le_max_right ..) yp)

/-- Absorption at the quarter scale uses the effective rank for all
vertex differences and works with any number of free coordinates. -/
theorem determinantQuarter_absorb (n : ℕ) (a v k d : ℝ) (ap : 0 ≤ a) (vp : 0 ≤ v)
    (kp : 0 ≤ k) (dp : 0 ≤ d) :
    ∃ c ≥ (0:ℝ), ∀ B ≥ (1:ℝ), ∀ s : ℕ, 8 ≤ s → ∀ E D V : ℝ, 0 ≤ D →
      let L := B^(1/4:ℝ)
      let W := B^((n:ℝ)-5/4)
      let Y := B^((n:ℝ)-3-1/4)
      D ≤ E+d*W → E^2 ≤ k*B^n*V → V ≤ a*Y+v*D/L^s →
      D ≤ c*W ∧ V ≤ c*Y := by
  obtain ⟨c,pos,use⟩ := tableScale_absorb n (1/4) (by norm_num) a v k d ap vp kp dp
  refine ⟨c,pos,?_⟩
  intro B bo s rank
  have size : (8:ℝ)≤s := by exact_mod_cast rank
  simpa only [show (1+(1:ℝ)/4)=5/4 by norm_num] using use B bo s (by linarith)

end DimensionGrowth
