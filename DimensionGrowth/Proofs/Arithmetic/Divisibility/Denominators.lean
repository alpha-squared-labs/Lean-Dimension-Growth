/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Divisibility.DenominatorValues

/-! The two-pole bound for parameters of an integral affine chart. -/

public noncomputable section
open NumberField MvPolynomial
open scoped BigOperators

namespace DimensionGrowth

private theorem distinctPoleDet {k : Type*} [Field k] {p q : Point k 2} (hne : p ≠ q) :
    p.rep 0*q.rep 1-p.rep 1*q.rep 0 ≠ 0 := by
  intro h
  apply hne
  rw [← p.mk_rep,← q.mk_rep]
  apply (Projectivization.mk_eq_mk_iff' k _ _ _ _).mpr
  by_cases hq : q.rep 1 = 0
  · have hq₀ : q.rep 0 ≠ 0 := fun hz ↦ q.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
    have hp₁ : p.rep 1 = 0 := (mul_eq_zero.mp (by simpa [hq] using h : p.rep 1*q.rep 0 = 0)).resolve_right hq₀
    refine ⟨p.rep 0/q.rep 0,funext fun i ↦ ?_⟩
    fin_cases i <;> simp [hq,hq₀,hp₁]
  · refine ⟨p.rep 1/q.rep 1,funext fun i ↦ ?_⟩
    fin_cases i
    · change p.rep 1/q.rep 1*q.rep 0 = p.rep 0
      field_simp
      linear_combination -h
    · simp [hq]

/-- Two distinct projective poles recover the integral pair, even when
their two root fields differ. -/
theorem poleLinearValue_pair_injective {K : Type} [Field K] [NumberField K]
    {p q : Point (Alg K) 2} (hne : p ≠ q) :
    Function.Injective (fun z : Fin 2 → 𝓞 K ↦ (poleLinearValue p z,poleLinearValue q z)) := by
  let ι := algebraMap (𝓞 K) (Alg K)
  have inc : Function.Injective ι := by
    dsimp [ι]; rw [IsScalarTower.algebraMap_eq (𝓞 K) K (Alg K)]
    exact (algebraMap K _).injective.comp RingOfIntegers.coe_injective
  intro z t eq
  have h₁ : ι (z 0)*p.rep 1-ι (z 1)*p.rep 0 = ι (t 0)*p.rep 1-ι (t 1)*p.rep 0 := congrArg Prod.fst eq
  have h₂ : ι (z 0)*q.rep 1-ι (z 1)*q.rep 0 = ι (t 0)*q.rep 1-ι (t 1)*q.rep 0 := congrArg Prod.snd eq
  funext i
  apply inc
  apply mul_right_cancel₀ (distinctPoleDet hne)
  fin_cases i
  · change ι (z 0)*_ = ι (t 0)*_
    linear_combination p.rep 0*h₂-q.rep 0*h₁
  · change ι (z 1)*_ = ι (t 1)*_
    linear_combination p.rep 1*h₂-q.rep 1*h₁

private theorem denominatorBudget (e m : ℕ) (c A : ℝ) (hA : 1 ≤ A) :
    ∃ J : ℕ, 0 < J ∧ ∀ B ≥ (2 : ℝ), let H := B^A
      2 ≤ B^J ∧ 4*(c*H)*H ≤ B^J ∧
      ((2+e-1).choose e : ℝ)*H*(2*H)^e*(m:ℝ)^(2*e) ≤ B^J := by
  let V : ℝ := ((2+e-1).choose e : ℝ)*2^e*(m:ℝ)^(2*e)
  let l := max 2 (e+1)
  let s := ⌈A⌉₊
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max (4*c) V) (by norm_num : (1:ℝ) < 2)
  refine ⟨k+1+s*l,by omega,?_⟩
  intro B hB H
  have hB₁ : 1 ≤ B := by linarith
  have hB₀ : 0 ≤ B := by linarith
  have hH : 1 ≤ H := Real.one_le_rpow hB₁ (by linarith)
  have coeff : max (4*c) V ≤ B^(k+1) :=
    hk.le.trans ((pow_le_pow_left₀ (by norm_num) hB k).trans (pow_le_pow_right₀ hB₁ (by omega)))
  have power {i : ℕ} (hi : i ≤ l) : H^i ≤ B^(s*l) := by
    rw [pow_mul]
    refine (pow_le_pow_right₀ hH hi).trans (pow_le_pow_left₀ (zero_le_one.trans hH) ?_ _)
    exact (Real.rpow_le_rpow_of_exponent_le hB₁ (Nat.le_ceil A)).trans_eq (Real.rpow_natCast ..)
  constructor
  · exact hB.trans (by simpa only [pow_one] using pow_le_pow_right₀ hB₁ (by omega : 1 ≤ k+1+s*l))
  rw [pow_add]
  constructor
  · calc
      _ = (4*c)*H^2 := by ring
      _ ≤ _ := mul_le_mul ((le_max_left ..).trans coeff) (power (le_max_left ..)) (sq_nonneg _) (by positivity)
  · calc
      _ = V*H^(e+1) := by dsimp only [V]; rw [mul_pow,pow_succ]; ring
      _ ≤ _ := mul_le_mul ((le_max_right ..).trans coeff) (power (le_max_right ..))
        (pow_nonneg (zero_le_one.trans hH) _) (by positivity)

/-- Integrality of the affine coordinates gives simultaneous divisibility
in the original integer ring for any integral representative. -/
private theorem parameterRatios {K : Type} [Field K] [NumberField K] {n e : ℕ}
    (Q : Fin (n+1) → Poly (𝓞 K) 2) (f : Fin (n+1) → Poly K 2)
    (model : ∀ j, MvPolynomial.map (algebraMap (𝓞 K) K) (Q j) = f j)
    (hom : ∀ j, (f j).IsHomogeneous e) {B A : ℝ} {x : Point K 2}
    (hx : x ∈ denominatorPoints f B A) (z : Fin 2 → 𝓞 K) {a : K}
    (rep : (fun i ↦ (z i : K)) = a • x.rep) :
    ∀ j, eval z (Q (Fin.last n)) ∣ eval z (Q j) := by
  let ι := algebraMap (𝓞 K) K
  have val (j) : ι (eval z (Q j)) = a^e * eval x.rep (f j) := by
    rw [map_eval, show ι ∘ z = _ from rep,model,(hom j).eval_smul]
  intro j
  induction j using Fin.lastCases with
  | last => exact dvd_refl _
  | cast i =>
    let y := eval x.rep (f i.castSucc) / eval x.rep (f (Fin.last n))
    have inty : IsIntegral ℤ y := (hx.2.2 i).1
    let b : 𝓞 K := ⟨y,inty⟩
    refine ⟨b,RingOfIntegers.coe_injective (K := K) ?_⟩
    change ι (eval z (Q i.castSucc)) = ι (eval z (Q (Fin.last n)) * b)
    rw [map_mul,val,val,mul_assoc]
    congr 1
    change _ = eval x.rep (f (Fin.last n)) * (eval x.rep (f i.castSucc) / eval x.rep (f (Fin.last n)))
    field_simp [hx.2.1]

/-- Uniform two-pole count over an arbitrary fixed number field. -/
theorem twoDenominatorRoots_bound : Claim.twoDenominatorRoots := by
  classical
  intro K _ _ n e A η hA hη
  obtain ⟨c,hc,m,hm,balanced⟩ := balancedBinaryContent K
  obtain ⟨J,hJ,budget⟩ := denominatorBudget e m c A hA
  let ε := η/(2*(J:ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C,hC,values⟩ := binaryPoleValues K e hε
  refine ⟨C^2,?_⟩
  intro B f hB data baseFree poles
  let H := B^A
  let T := B^J
  have hB₁ : 1 ≤ B := by linarith
  have hH : 1 ≤ H := Real.one_le_rpow hB₁ (by linarith)
  obtain ⟨hT,small,fixed⟩ := budget B hB
  choose Q model hom coeff using fun i ↦ integralFormModel (f i) (data i).1 hH (data i).2
  let last := Fin.last n
  by_cases hF : Q last = 0
  · have hf : f last = 0 := by rw [← model, hF,map_zero]
    have empty : denominatorPoints f B A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      hp.2.1 (by change eval p.rep (f last) = 0; rw [hf,map_zero])
    rw [empty]
    exact ⟨Set.finite_empty, by simp; positivity⟩
  have geoval (x : Point (Alg K) 2) (i) : aeval x.rep (Q i) = eval x.rep (geometric (f i)) := by
    rw [geometric,← model, map_map,← IsScalarTower.algebraMap_eq,eval_map]
    rfl
  choose z zrep zbox content using balanced
  have sizes {x} (hx : x ∈ denominatorPoints f B A) (i) (v : InfinitePlace K) :
      v (z x i : K) ≤ c*H := by
    have hbox := (zbox x).2 i v
    exact le_of_pow_le_pow_left₀ Module.finrank_pos.ne' (by positivity)
      ((hbox.trans (mul_le_mul_of_nonneg_left hx.1 (zero_le_one.trans hc))).trans
        (by simpa using pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hc hH) (Module.finrank_pos (R := ℚ) (M := K))))
  have forPole (p : Point (Alg K) 2) (hp : p ∈ hypersurface (geometric (f last))) :
      ∃ S : Set (Alg K), CardBound S (C*T^ε) ∧ ∀ x ∈ denominatorPoints f B A, poleLinearValue p (z x) ∈ S := by
    obtain ⟨j,hj⟩ := baseFree p
    obtain ⟨S,cb,inS⟩ := values (Q last) (Q j) p m H (c*H) T hF (hom last) (hom j)
      ((geoval p last).trans hp) (by rwa [geoval]) hm hH (by positivity) hT (coeff last) (coeff j) small fixed
    refine ⟨S,cb,?_⟩
    intro x hx
    obtain ⟨a,ha,rep⟩ := zrep x
    exact inS _ (sizes hx) (content x) (parameterRatios Q f model (fun i ↦ (data i).1) hx _ rep j)
  obtain ⟨p,q,hpq,hp,hq⟩ := poles
  obtain ⟨S,sb,hs⟩ := forPole p hp
  obtain ⟨U,ub,hu⟩ := forPole q hq
  let pair := fun x ↦ (poleLinearValue p (z x),poleLinearValue q (z x))
  have into : Set.MapsTo pair (denominatorPoints f B A) (S ×ˢ U) := fun x hx ↦ ⟨hs x hx,hu x hx⟩
  have inj : Function.Injective pair := by
    intro x y eq
    have h := poleLinearValue_pair_injective hpq eq
    obtain ⟨a,ha,ax⟩ := zrep x
    obtain ⟨b,hb,by'⟩ := zrep y
    have scaled : a • x.rep = b • y.rep := ax.symm.trans (h ▸ by')
    rw [← x.mk_rep,← y.mk_rep]
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
    refine ⟨a⁻¹*b,?_⟩
    rw [mul_smul,← scaled,inv_smul_smul₀ ha]
  have finite := sb.1.prod ub.1
  refine ⟨Set.Finite.of_injOn into inj.injOn finite,?_⟩
  calc
    _ ≤ ((S ×ˢ U).ncard : ℝ) := Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ into inj.injOn finite)
    _ = (S.ncard : ℝ) * U.ncard := by rw [Set.ncard_prod,Nat.cast_mul]
    _ ≤ (C*T^ε)*(C*T^ε) := mul_le_mul sb.2 ub.2 (Nat.cast_nonneg _) (by positivity)
    _ = _ := by
      rw [show (C*T^ε)*(C*T^ε) = C^2*(T^ε*T^ε) by ring, ← Real.rpow_add (by dsimp [T]; positivity)]
      dsimp only [T]
      rw [← Real.rpow_natCast_mul (by linarith : 0 ≤ B)]
      congr 2
      dsimp [ε]; field_simp; ring

end DimensionGrowth
