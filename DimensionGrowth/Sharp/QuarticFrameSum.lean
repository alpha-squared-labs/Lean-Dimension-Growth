/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
public import DimensionGrowth.Sharp.QuarticMargins
public import DimensionGrowth.Sharp.QuarticFrameTransfer
public import DimensionGrowth.Sharp.QuarticWeights
public import DimensionGrowth.Sharp.MinimumMoment
import Mathlib.Tactic

/-! Three moments for rank-four sections, with a common choice of η and of the frame scale. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpPlane SharpBox


def Claim.quarticFrameSum : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r g : ℕ), 6 ≤ r → ∀ A ≥ (1:ℝ),
    ∃ η a : ℝ, 0 < η ∧ 2 ≤ a ∧ ∀ s ≥ (1:ℝ), ∃ C > (0:ℝ),
    ∀ F : Poly K (r+1), geoForm 4 F → ∀ B ≥ (2:ℝ), coeffHeight F ≤ B →
    ∀ S : Finset (Submodule K (Vec K (r+1))),
      (∀ U ∈ S, finrank K U = 4 ∧ planeHeight U ≤ A*B^(sectionPower r)) →
    ∀ exc : Submodule K (Vec K (r+1)) → Bool,
    ∀ V : Set (Vec (Alg K) (4*(r+1))), complexity V g → dimAtMost V ((4*(r+1)-1:ℕ):ℤ) →
    (∀ z : Fin 4 → Vec K (r+1), LinearIndependent K z →
      let U := Submodule.span K (Set.range z)
      U ∈ S → exc U = true → geometricFrame z ∈ V) →
    ∑ U ∈ S, B^(3*η)*price (s*(B/relMinimum U 1)) (fibreHeight F U a) (exc U) ≤
      C*B^((r:ℝ)-1)

private theorem powerSum {ι : Type*} (S : Finset ι) (μ : ι → ℝ) (one : ∀ i ∈ S, 1 ≤ μ i)
    {B A s : ℝ} (hb : 1 ≤ B) (ha : 1 ≤ A) (hs : 1 ≤ s)
    {C : ℝ} (hc : 0 < C) {p u q d : ℝ} (le : p+q*u ≤ d)
    (sum : ∑ i ∈ S, ((μ i)^p)⁻¹ ≤ C*(A*B^q)^u) :
    ∑ i ∈ S, (s*(B/μ i))^p ≤ s^p*C*A^u*B^d := by
  have bp := zero_lt_one.trans_le hb
  have eq (i) (hi : i ∈ S) : (s*(B/μ i))^p = s^p*B^p*((μ i)^p)⁻¹ := by
    have hi' := zero_le_one.trans (one i hi)
    rw [Real.mul_rpow (zero_le_one.trans hs) (div_nonneg bp.le hi'),Real.div_rpow bp.le hi',
      div_eq_mul_inv,mul_assoc]
  rw [Finset.sum_congr rfl eq,←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left sum (by positivity)).trans (expandSimple hb ha hs hc le)

set_option maxHeartbeats 1200000 in
theorem Result.quarticFrameSum : Claim.quarticFrameSum := by
  intro K _ _ r g hr A hA
  have r6 : (6:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨qp,q1,_,_,η,he,h₁,h₂,h₃⟩ := timeBounds r6
  obtain ⟨c,hc,all⟩ := sharpMinimumMoment K (r+1) 4 (by decide) (4/3) η (by norm_num) (by norm_num) he
  obtain ⟨e,he',exception⟩ := sharpExceptionalMoment K r 3 1 g (5/3) (by norm_num) (by norm_num)
  obtain ⟨w,a,hw,ha,moment⟩ := quarticWeightedMoment K r A (3/2) (1/8) η
    hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) he
  refine ⟨η,a,he,ha,?_⟩
  intro s hs
  let u := (r:ℝ)+1-1/3+η
  let v := (r:ℝ)+1-1/2
  let y := (r:ℝ)+1-2/3
  let c₁ := s^(4/3:ℝ)*c*A^u
  let c₂ := s^(3/2:ℝ)*w*A^v
  let c₃ := s^(5/3:ℝ)*e*A^y
  refine ⟨c₁+c₂+c₃,by unfold c₁ c₂ c₃; positivity,?_⟩
  intro F geo B big height S members exc V cx dim test
  have hb : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le hb
  let q := sectionPower r
  let R := A*B^q
  let d := (r:ℝ)-1-3*η
  let μ (U : Submodule K (Vec K (r+1))) := relMinimum U 1
  let X U := s*(B/μ U)
  have one (U) (h : U ∈ S) : 1 ≤ μ U := relMinimum_one_le U le_rfl (by rw [(members U h).1]; decide)
  have hr' : 1 ≤ R := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hb qp.le)
  have cap : R ≤ A*B := mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hb q1.le).trans_eq (Real.rpow_one B)) (zero_le_one.trans hA)
  have first : ∑ U ∈ S, (X U)^(4/3:ℝ) ≤ c₁*B^d := by
    have h := all R hr' S members
    rw [show ((↑(r+1:ℕ):ℝ)-(4/3)/↑(4:ℕ)+η) = u by unfold u; push_cast; ring] at h
    exact powerSum S μ one hb hA hs hc h₁ h
  have second : ∑ U ∈ S, (X U)^(3/2:ℝ)*(fibreHeight F U a)^(-1/8:ℝ) ≤ c₂*B^d := by
    have h := moment F B R geo.1 geo.irreducible.ne_zero hb
      (height.trans ((Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hb hA)))
      hr' cap S members (fun U ↦ fibreHeight F U a) (fun _ _ ↦ le_rfl)
    rw [show (↑r+(1-(3/2+4*(1/8))/4):ℝ) = v by unfold v; ring,
      show (-(1/8):ℝ) = -1/8 by ring] at h
    let f U := (B/μ U)^(3/2:ℝ)*(fibreHeight F U a)^(-1/8:ℝ)
    have eq (U) (h : U ∈ S) : (X U)^(3/2:ℝ)*(fibreHeight F U a)^(-1/8:ℝ) =
        s^(3/2:ℝ)*f U := by
      unfold X f
      rw [Real.mul_rpow (zero_le_one.trans hs) (div_nonneg bp.le (zero_le_one.trans (one U h))),mul_assoc]
    rw [Finset.sum_congr rfl eq,←Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ s^(3/2:ℝ))).trans ?_
    rw [Real.rpow_add bp (3/2) η,show s^(3/2:ℝ)*(w*(B^(3/2:ℝ)*B^η)*R^v) =
      s^(3/2:ℝ)*B^(3/2:ℝ)*(w*B^η*R^v) by ring]
    exact expand hb hA hs hw h₂ (v:=(3/2:ℝ)+η) rfl
  have third : ∑ U ∈ S, (if exc U then (X U)^(5/3:ℝ) else 0) ≤ c₃*B^d := by
    let P := S.filter (fun U ↦ exc U = true)
    have sub (U) (h : U ∈ P) := (Finset.mem_filter.mp h).1
    have h := exception R hr' P (fun U h ↦ members U (sub U h)) V cx dim
      (fun z li mem ↦ test z li (Finset.mem_filter.mp mem).1 (Finset.mem_filter.mp mem).2)
    rw [show ((r:ℝ)+1-(5/3+↑(1:ℕ))/(↑(3:ℕ)+1)) = y by unfold y; push_cast; ring] at h
    rw [←Finset.sum_filter]
    exact powerSum P μ (fun U h ↦ one U (sub _ h)) hb hA hs he' h₃ h
  rw [←Finset.mul_sum]
  unfold price
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add first second) third)
    (by positivity : 0 ≤ B^(3*η))).trans_eq ?_
  rw [←add_mul,←add_mul,←mul_assoc,mul_comm (B^(3*η)),mul_assoc,←Real.rpow_add bp,
    show 3*η+d = r-1 by dsimp [d]; ring]

end DimensionGrowth
