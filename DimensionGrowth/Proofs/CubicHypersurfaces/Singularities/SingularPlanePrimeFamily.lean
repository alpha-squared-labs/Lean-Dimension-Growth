/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPlaneInterpolation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! A bounded list of primes for the curve determinant method in the
small-degree range. Even when the dyadic window is very large, the
number of primes used for the original curve is polylogarithmic. -/

public noncomputable section
open Module MvPolynomial NumberField Filter
open scoped Classical
namespace DimensionGrowth

private theorem thinWeightedFinset {ι : Type} (S : Finset ι) (w : ι → ℝ) {E : ℝ}
    (ep : 0≤E) (unit : ∀ i∈S, 1≤w i) (enough : E<∑ i∈S, w i) :
    ∃ T⊆S, (T.card:ℝ)≤E+1 ∧ E<∑ i∈T, w i := by
  let family := S.powerset.filter (fun T ↦ E<∑ i∈T, w i)
  have member : S∈family := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _,enough⟩
  obtain ⟨T,hT,minimum⟩ := family.exists_min_image Finset.card ⟨S,member⟩
  obtain ⟨sub,mass⟩ := Finset.mem_filter.mp hT
  have incl := Finset.mem_powerset.mp sub
  obtain ⟨i,hi⟩ : T.Nonempty := by
    by_contra! empty
    exact ep.not_gt (by simpa only [empty,Finset.sum_empty] using mass)
  let U := T.erase i
  have uT : U⊆T := Finset.erase_subset i T
  have cap : ∑ j∈U, w j≤E := by
    by_contra! lower
    have belongs : U∈family := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (uT.trans incl),lower⟩
    exact (Finset.card_erase_lt_of_mem hi).not_ge (minimum U belongs)
  have small : (U.card:ℝ)≤∑ j∈U, w j := by
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using
      (Finset.sum_le_sum (s:=U) (f:=fun _ ↦ (1:ℝ)) (fun j hj ↦ unit j (incl (uT hj))))
  have plus : (U.card:ℝ)+1=T.card := by exact_mod_cast Finset.card_erase_add_one hi
  exact ⟨T,incl,by linarith only [plus,small,cap],mass⟩

/-- In a sufficiently large dyad one can avoid the divisors of δ
and exceed any prescribed log-norm mass below Q/8−[K:ℚ] log δ.
The number of distinct selected prime ideals never exceeds E+1. -/
theorem primeDyad_thinAvoidDegree (K : Type) [Field K] [NumberField K] :
    ∃ Q₀≥(3:ℝ), ∀ {δ : ℕ}, 0<δ → ∀ {Q E : ℝ}, Q₀≤Q → 0≤E →
      E+(finrank ℚ K:ℝ)*Real.log δ<Q/8 →
      ∃ S : Finset (Ideal (𝓞 K)), (∀ P∈S, P∈primeDyad K Q ∧ (δ:𝓞 K)∉P) ∧
        (S.card:ℝ)≤E+1 ∧ E<∑ P∈S, Real.log (P.absNorm:ℝ) := by
  obtain ⟨Q₁,prime⟩ := eventually_atTop.mp (primeDyad_lower K)
  let Q₀ := max 3 Q₁
  refine ⟨Q₀,le_max_left ..,?_⟩
  intro δ positive Q E large ep fits
  let all := (primeDyad_finite K Q).toFinset
  let w (P : Ideal (𝓞 K)) := Real.log (P.absNorm:ℝ)
  let bad := all.filter (fun P ↦ (δ:𝓞 K)∈P)
  let good := all.filter (fun P ↦ (δ:𝓞 K)∉P)
  have inc (P) (hP : P∈all) := (primeDyad_finite K Q).mem_toFinset.mp hP
  have qThree : 3≤Q := (le_max_left ..).trans large
  have qp : 0<Q := by linarith
  have lp : 1≤Real.log Q := (Real.le_log_iff_exp_le qp).mpr (Real.exp_one_lt_three.le.trans qThree)
  have low (P) (hP : P∈all) : Real.log Q≤w P := Real.log_le_log qp (inc P hP).2.2.1
  have normPos (P) (hP : P∈all) := qp.trans_le (inc P hP).2.2.1
  have n := prime Q ((le_max_right ..).trans large)
  rw [Set.ncard_eq_toFinset_card _ (primeDyad_finite K Q)] at n
  have mass : Q/8≤∑ P∈all, w P := by
    have bound := (div_le_iff₀ (zero_lt_one.trans_le lp)).mp n
    have compare : (all.card:ℝ)*Real.log Q≤∑ P∈all, w P := by
      simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum (s:=all) (f:=fun _ ↦ Real.log Q) low
    exact (show Q/8≤(all.card:ℝ)*Real.log Q by linarith only [bound]).trans compare
  have badNum := certificate_primeNormProduct K bad
    (fun P hP ↦ (inc P (Finset.mem_filter.mp hP).1).2.1.isMaximal (inc P (Finset.mem_filter.mp hP).1).1)
    (δ:𝓞 K) (Nat.cast_ne_zero.mpr positive.ne') (fun _ hP ↦ (Finset.mem_filter.mp hP).2)
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank] at badNum
  have bd : ∑ P∈bad, w P≤(finrank ℚ K:ℝ)*Real.log δ := by
    have nonzero (P) (hP : P∈bad) := normPos P (Finset.mem_filter.mp hP).1
    have c : (∏ P∈bad, (P.absNorm:ℝ))≤(δ:ℝ)^finrank ℚ K := by exact_mod_cast badNum
    have raw := Real.log_le_log (Finset.prod_pos nonzero) c
    rwa [Real.log_prod (s:=bad) (fun P hP ↦ (nonzero P hP).ne'),Real.log_pow] at raw
  have sum : (∑ P∈bad, w P)+(∑ P∈good, w P)=∑ P∈all, w P :=
    Finset.sum_filter_add_sum_filter_not all (fun P ↦ (δ:𝓞 K)∈P) w
  obtain ⟨S,incl,card,weight⟩ := thinWeightedFinset good w ep
    (fun P hP ↦ lp.trans (low P (Finset.mem_filter.mp hP).1)) (by linarith only [fits,mass,bd,sum])
  exact ⟨S,fun P hP ↦ ⟨inc P (Finset.mem_filter.mp (incl hP)).1,(Finset.mem_filter.mp (incl hP)).2⟩,card,weight⟩

/-- For δ≤3(1+log B) and every Q above a fixed multiple of
(1+log B)^4 choose only O_K((1+log B)^4) primes in [Q,2Q].
One proper equation contains every original point singular at all of them. -/
theorem smallDegreePlane_singularFamily (K : Type) [Field K] [NumberField K] :
    ∃ M≥(1:ℝ), ∃ A≥(1:ℝ), ∀ {δ : ℕ} (F : Poly K 3) (B Q : ℝ), F.IsHomogeneous δ → F≠0 →
      2≤δ → 2≤B → let L := 1+Real.log B; (δ:ℝ)≤3*L → M*L^4≤Q →
      ∃ (model : PlaneCurveIntegralFrame F δ A) (S : Finset (Ideal (𝓞 K))) (H : Poly K 3),
        (S.card:ℝ)≤M*L^4 ∧ (∀ P∈S, P∈primeDyad K Q ∧ A<P.absNorm) ∧ H≠0 ∧ H.IsHomogeneous (δ-1) ∧
        ∀ p∈atHeight (hypersurface F) B, (∀ P (_hP : P∈S) (maximal : P.IsMaximal),
          residueOrderAtLeast P maximal model.equation (model.x p) 2) → p∈hypersurface H := by
  obtain ⟨A,aOne,models⟩ := planeCurveIntegralFrames K
  obtain ⟨Q₀,qThree,select⟩ := primeDyad_thinAvoidDegree K
  let d : ℝ := finrank ℚ K
  let C := 75*(3*Real.log 2*d+Real.log A+1)
  let M := max (max Q₀ (A+1)) (8*(C+3*d+1))
  have dp : 0≤d := Nat.cast_nonneg _
  have cp : 0≤C := by dsimp only [C]; positivity [Real.log_nonneg (show (1:ℝ)≤2 by norm_num),Real.log_nonneg aOne]
  have mA : A<M := (lt_add_one A).trans_le ((le_max_right ..).trans (le_max_left ..))
  have mQ : Q₀≤M := (le_max_left ..).trans (le_max_left ..)
  have mC : 8*(C+3*d+1)≤M := le_max_right ..
  refine ⟨M,aOne.trans mA.le,A,aOne,?_⟩
  intro δ F B Q hom nf dtwo btwo L dSmall scale
  let E := C*L^4
  have lp : 1≤L := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have l4 : 1≤L^4 := one_le_pow₀ lp
  have lsmall : L≤L^4 := le_self_pow₀ lp (by decide : 4≠0)
  have epos : 0≤E := mul_nonneg cp (zero_le_one.trans l4)
  have mq : M≤Q := (le_mul_of_one_le_right (aOne.trans mA.le |> zero_le_one.trans) l4).trans scale
  have logδ : Real.log δ≤3*L^4 := (Real.log_le_self (by positivity : (0:ℝ)≤δ)).trans
    (dSmall.trans (mul_le_mul_of_nonneg_left lsmall (by norm_num)))
  have fits : E+d*Real.log δ<Q/8 := by
    have cwide := mul_le_mul_of_nonneg_right mC (zero_le_one.trans l4)
    have err := mul_le_mul_of_nonneg_left logδ dp
    dsimp only [E]
    linarith only [cwide,scale,err,l4]
  obtain ⟨S,good,card,mass⟩ := select (by omega : 0<δ) (mQ.trans mq) epos fits
  obtain ⟨model⟩ := models F hom nf
  have maximal (P) (hP : P∈S) := (good P hP).1.2.1.isMaximal (good P hP).1.1
  have content (P) (hP : P∈S) := (mA.trans_le mq).trans_le (good P hP).1.2.2.1
  let t := δ-1
  have tSmall : (t:ℝ)≤3*L := (Nat.cast_le.mpr (Nat.sub_le δ 1)).trans dSmall
  have normPos (P) (hP : P∈S) := (zero_lt_one.trans_le aOne).trans (content P hP)
  have budget := ternaryInterpolation_logBound K aOne btwo (by omega : 1≤t) tSmall
  obtain ⟨H,nH,hH,van⟩ := singularPlane_globalEquation model aOne (by linarith : 1≤B)
    S maximal content (fun P hP ↦ (good P hP).2) (by
      apply (Real.log_lt_log_iff (by positivity) (Finset.prod_pos normPos)).mp
      rw [Real.log_prod (s:=S) (fun P hP ↦ (normPos P hP).ne')]
      exact budget.trans_lt mass)
  refine ⟨model,S,H,card.trans ?_,fun P hP ↦ ⟨(good P hP).1,content P hP⟩,nH,hH,?_⟩
  · exact (show E+1≤(C+1)*L^4 by dsimp [E]; linarith only [l4]).trans
      (mul_le_mul_of_nonneg_right (by linarith only [mC,cp,dp]) (zero_le_one.trans l4))
  · exact fun p hp h ↦ van p hp (fun P hP ↦ h P hP (maximal P hP))

end DimensionGrowth
