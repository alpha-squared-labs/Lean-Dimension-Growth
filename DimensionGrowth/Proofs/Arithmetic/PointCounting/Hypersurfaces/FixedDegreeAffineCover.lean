/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.DilatedHomogenization
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.FiniteFieldPlaneCurveCount
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.AuxiliaryCovers
import Mathlib.Tactic

/-! A proper cut of an affine surface with geometrically integral
leading form of degree d ≥ 4. The point height and the gain in the
coefficient height hold on the same translated, dilated model. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- A bounded translation retains a fraction 1-ξ of the dilation gain
B^d in relative coefficient height. -/
theorem fixedDegreeAffine_dilation (K : Type) [Field K] [NumberField K] (n d : ℕ)
    {ξ : ℝ} (pos : 0<ξ) (small : ξ≤1) :
    ∃ M ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∀ (f : Poly K n) (B : ℝ), 2≤B → f.totalDegree=d →
      homogeneousComponent d f≠0 → ∃ (l : K) (nl : l≠0) (a : Vec K n),
        B^((d:ℝ)*(1-ξ)) ≤ C*coeffHeight (dilatedHomogenization f d l a) ∧
        ∀ x∈integralBox K n B, (dilationPoint a nl x).mulHeight ≤ M*B := by
  classical
  obtain ⟨T,C,one,specialize⟩ := affineDilation_specialization K n d pos small
  let shift (t : ℤ) (i : Fin n) := t^((d+1)^i.val)
  obtain ⟨M,mOne,points⟩ := dilationPoint_box K (T.image shift)
  refine ⟨M,mOne,C,one,?_⟩
  intro f B big deg top
  have bp : 0<B := by linarith
  obtain ⟨l,nl,cube,box⟩ := points B big
  rw [Height.mulHeight₁_pow] at cube
  have scale : B≤Height.mulHeight₁ (l:K) :=
    le_of_pow_le_pow_left₀ (by decide : 3≠0) (Height.mulHeight₁_pos _).le cube
  obtain ⟨t,ht,height⟩ := specialize f ((l:K)^d) deg.le top (pow_ne_zero _ nl)
  let a (i : Fin n) : K := (shift t i : K)
  let Q := dilatedHomogenization f d (l:K) a
  have origin : eval (Fin.append (0 : Vec K n) (1 : Vec K 1)) Q =
      eval (fun i ↦ (t:K)^((d+1)^i.val)) f := by
    change eval (Fin.append (0 : Vec K n) (fun _ ↦ 1)) (dilatedHomogenization f d (l:K) a)=_
    rw [dilatedHomogenization_eval,smul_zero,one_smul,zero_add,homogenized_atOne f deg.le]
    apply congrArg (fun y : Vec K n ↦ eval y f)
    funext i; simp only [a,shift,Int.cast_pow]
  have gain := height Q (dilatedHomogenization_homogeneous f d (l:K) a).totalDegree_le origin
    (dilatedHomogenization_boundary f d (l:K) a)
  have lower : B^(d:ℝ) ≤ Height.mulHeight₁ ((l:K)^d)*coeffHeight (homogeneousComponent d f) := by
    rw [Real.rpow_natCast,Height.mulHeight₁_pow]
    exact (pow_le_pow_left₀ bp.le scale d).trans
      (le_mul_of_one_le_right (pow_nonneg (Height.mulHeight₁_pos _).le d) (Height.one_le_mulHeight _))
  refine ⟨l,nl,a,?_,box _ (Finset.mem_image_of_mem shift ht)⟩
  rw [Real.rpow_mul bp.le]
  exact (Real.rpow_le_rpow (Real.rpow_nonneg bp.le _) lower (sub_nonneg.mpr small)).trans gain

/-- A proper auxiliary equation in the original affine coordinates has
degree O(B^(1/2+η)), including for quartics and singular boundaries. -/
theorem fixedDegreeAffine_originalCut (K : Type) [Field K] [NumberField K] (d : ℕ) (four : 4≤d)
    {η : ℝ} (pos : 0<η) :
    ∃ D > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), f.totalDegree=d →
      geoForm d (homogeneousComponent d f) → 2≤B → ∃ (m : ℕ) (H : Poly K 4),
        (m:ℝ) ≤ D*B^(1/2+η) ∧ H.IsHomogeneous m ∧ ¬dilatedHomogenization f d 1 0 ∣ H ∧
        ∀ x∈zeroBox f B, eval (Fin.snoc x 1) H=0 := by
  let ξ := min η 1
  have xp : 0<ξ := lt_min pos zero_lt_one
  have small : ξ≤1 := min_le_right ..
  obtain ⟨M,mOne,C,cOne,dilate⟩ := fixedDegreeAffine_dilation K 3 d xp small
  obtain ⟨A,ap,cover⟩ := fixedDegreeCover publishedCover.1 K 2 d (by decide) (by omega) (η/2) (by positivity)
  let r := (d:ℝ)^(1/2:ℝ)
  have dFour : (4:ℝ)≤d := by exact_mod_cast four
  have dp : 0<(d:ℝ) := by linarith
  have two : (2:ℝ)≤r := by
    change (2:ℝ)≤(d:ℝ)^(1/2:ℝ)
    rw [←Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) dp.le).mpr (by linarith)
  have rp : 0<r := by linarith
  let α := 3/(2*r)
  let w := -1/(2*(d:ℝ)*r)
  let γ := (d:ℝ)*(1-ξ)
  let E := M^α*(C⁻¹)^w
  have mp := zero_lt_one.trans_le mOne
  have cp := zero_lt_one.trans_le cOne
  have ep : 0<E := mul_pos (Real.rpow_pos_of_pos mp _) (Real.rpow_pos_of_pos (inv_pos.mpr cp) _)
  have wNeg : w≤0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have beta : α+γ*w ≤ 1/2+η/2 := by
    have eq : α+γ*w=(2+ξ)/(2*r) := by dsimp [α,γ,w]; field_simp; ring
    rw [eq]
    apply (div_le_iff₀ (by positivity)).mpr
    have bound := mul_le_mul_of_nonneg_left two (show 0≤1+η by linarith)
    linarith only [bound,show ξ≤η from min_le_left ..,pos]
  refine ⟨A*M^(η/2)*(1+E),by positivity,?_⟩
  intro f B deg top big
  have bOne : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bOne
  obtain ⟨l,nl,a,gain,points⟩ := dilate f B big deg top.irreducible.ne_zero
  let Q := dilatedHomogenization f d l a
  have geo : geoForm d Q := dilatedHomogenization_geo top nl a
  have tBig : 2≤M*B := big.trans (le_mul_of_one_le_left bp.le mOne)
  obtain ⟨m,P,cap,hom,proper,van⟩ := cover Q (M*B) geo tBig
  have lower : C⁻¹*B^γ ≤ coeffHeight Q := by
    rw [inv_mul_eq_div,div_le_iff₀ cp,mul_comm]
    exact gain
  have term : (M*B)^α*coeffHeight Q^w ≤ E*B^(1/2+η/2) := calc
    _ ≤ (M*B)^α*(C⁻¹*B^γ)^w := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) lower wNeg) (by positivity)
    _ = E*B^(α+γ*w) := by
      rw [Real.mul_rpow mp.le bp.le,Real.mul_rpow (inv_pos.mpr cp).le (Real.rpow_nonneg bp.le _),
        ←Real.rpow_mul bp.le,Real.rpow_add bp]
      dsimp only [E]; ring
    _ ≤ E*B^(1/2+η/2) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bOne beta) ep.le
  have bracket : 1+(M*B)^α*coeffHeight Q^w ≤ (1+E)*B^(1/2+η/2) := by
    linarith only [term,Real.one_le_rpow bOne (show 0≤1/2+η/2 by linarith)]
  change (m:ℝ)≤A*(M*B)^(η/2)*(1+(M*B)^(((2:ℝ)+1)/(2*r))*coeffHeight Q^w) at cap
  rw [show (2:ℝ)+1=3 by norm_num] at cap
  have size := cap.trans (mul_le_mul_of_nonneg_left bracket (by positivity))
  obtain ⟨H,homH,properH,read⟩ := dilatedHomogenization_pullbackCut nl a hom proper
  refine ⟨m,H,size.trans_eq ?_,homH,properH,?_⟩
  · have powers : B^(η/2)*B^(1/2+η/2)=B^(1/2+η) := by
      rw [←Real.rpow_add bp]; congr 1; ring
    rw [Real.mul_rpow mp.le bp.le,←powers]
    ring
  intro x hx
  rw [read]
  apply (dilationPoint_mem_iff nl hom).mp (van ⟨(dilationPoint_mem_iff nl geo.1).mpr ?_,points x hx.1⟩)
  exact (dilatedHomogenization_chart f deg.le l a x).trans (by rw [hx.2,mul_zero])

end DimensionGrowth
