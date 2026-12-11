/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumQuotientBox
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.Quadrics
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts

/-! Integral vectors on a geometrically integral ternary conic in the
actual image of a bounded original box. Its volume factor is the
relative Plücker height of the original six-dimensional kernel. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem ternaryConic_rectangular (rect : Claim.rectangularCone) (K : Type) [Field K] [NumberField K]
    (η : ℝ) (hη : 0 < η) : ∃ C ≥ (1:ℝ), ∀ (P : Poly K 3), geoForm 2 P →
      ∀ (e : Vec K 3 ≃ₗ[K] Vec K 3) (T : Vec ℝ 3) (R B : ℝ), 1 ≤ R → 2 ≤ B →
      (∀ i, R ≤ T i ∧ T i ≤ B^2) →
      CardBound (e '' {y | eval y P = 0} ∩ rectBox T) (C*B^η*R*∏ i, T i/R) := by
  let family : Set (Set (Vec K 3)) := {S | ∃ P : Poly K 3, geoForm 2 P ∧ S = {y | eval y P = 0}}
  have closed : ∀ S ∈ family, ∀ a : K, ∀ x ∈ S, a • x ∈ S := by
    rintro _ ⟨P,g,rfl⟩ a x (hx : eval x P = 0)
    change eval (a • x) P = 0
    rw [g.1.eval_smul,hx,mul_zero]
  have common (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, ∀ S ∈ family, ∀ (e : Vec K 3 ≃ₗ[K] Vec K 3) B, 1 ≤ B →
      CardBound (e '' S ∩ integralBox K 3 B) (C*B^(1+δ)) := by
    obtain ⟨a,_,count⟩ := quadricZeroBox K 3 hδ
    refine ⟨a*2^(1+δ),?_⟩
    rintro _ ⟨P,g,rfl⟩ e B hB
    let Q := linearPullback e.symm.toLinearMap P
    have geo := surjectiveQuotient_geoForm e.toLinearMap e.surjective g (G := Q) (fun x ↦ by simp [Q,eval_linearPullback])
    have bound := count Q geo (2*B) (by linarith)
    apply bound.subset (by
      rintro _ ⟨⟨x,(hx : eval x P = 0),rfl⟩,box⟩
      exact ⟨⟨box.1,fun j v ↦ (box.2 j v).trans (by linarith)⟩,by simpa [Q,eval_linearPullback] using hx⟩) |>.weaken
    norm_num only [Nat.cast_ofNat,show (3:ℝ)-2 = 1 by norm_num]
    rw [Real.mul_rpow (by norm_num) (zero_le_one.trans hB),mul_assoc]
  obtain ⟨c,estimate⟩ := rect K 3 family 1 2 (by norm_num) (by norm_num) closed common η hη
  refine ⟨max 1 c,le_max_left ..,?_⟩
  intro P g e T R B hR hB side
  apply (estimate _ ⟨P,g,rfl⟩ T R B hB hR (by simpa only [Real.rpow_two] using side) e).weaken
  rw [Real.rpow_one]
  have pos : 0 ≤ ∏ i, T i/R := Finset.prod_nonneg fun i _ ↦
    div_nonneg ((zero_le_one.trans hR).trans (side i).1) (zero_le_one.trans hR)
  gcongr
  exact le_max_right ..

theorem ternaryQuotient_conicCount (rect : Claim.rectangularCone) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (H η : ℝ) (hH : 1 ≤ H) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (Z : Vec K n →ₗ[K] Vec K 3), Function.Surjective Z → ∀ (R : ℝ), 2 ≤ R →
      planeHeight (LinearMap.ker Z) ≤ H*R → ∀ P : Poly K 3, geoForm 2 P →
      CardBound {y ∈ Z '' integralBox K n R | eval y P = 0} (C*R^(1+η)*planeHeight (LinearMap.ker Z)) := by
  obtain ⟨A,hA,minimum⟩ := minimumQuotientBox K n 3
  obtain ⟨D,hD,estimate⟩ := ternaryConic_rectangular rect K η hη
  let M := A*H
  have hm : 1 ≤ M := one_le_mul_of_one_le_of_one_le hA hH
  have mp := zero_lt_one.trans_le hm
  have dp := zero_lt_one.trans_le hD
  have ap := zero_lt_one.trans_le hA
  refine ⟨(D*M^η)*A,by positivity,?_⟩
  intro Z onto R hR height P geo
  have ru : 1 ≤ R := by linarith
  have rp := zero_lt_one.trans_le ru
  obtain ⟨e,T,unit,box,prod⟩ := minimum Z onto
  have upper (i) : T i ≤ M*R := calc
    T i ≤ ∏ j, T j := by
      rw [← Finset.prod_erase_mul _ T (Finset.mem_univ i)]
      exact le_mul_of_one_le_left (zero_le_one.trans (unit i)) (Finset.one_le_prod₀ fun j _ ↦ unit j)
    _ ≤ _ := prod.trans ((mul_le_mul_of_nonneg_left height ap.le).trans_eq (mul_assoc ..).symm)
  have cap (i) : R ≤ R*T i ∧ R*T i ≤ (M*R)^2 := ⟨le_mul_of_one_le_right rp.le (unit i),by
    rw [sq]
    exact mul_le_mul (le_mul_of_one_le_left rp.le hm) (upper i) (zero_le_one.trans (unit i)) (mul_nonneg mp.le rp.le)⟩
  have count := estimate P geo e (fun i ↦ R*T i) R (M*R) ru (hR.trans (le_mul_of_one_le_left rp.le hm)) cap
  let S := {y ∈ Z '' integralBox K n R | eval y P = 0}
  have maps : Set.MapsTo e S (e '' {y | eval y P = 0} ∩ rectBox (fun i ↦ R*T i)) := by
    rintro y ⟨⟨x,hx,rfl⟩,on⟩
    exact ⟨⟨Z x,on,rfl⟩,box R ru ⟨x,hx,rfl⟩⟩
  refine ⟨Set.Finite.of_injOn maps e.injective.injOn count.1,((Nat.cast_le.mpr
    (Set.ncard_le_ncard_of_injOn _ maps e.injective.injOn count.1)).trans count.2).trans ?_⟩
  simp only [mul_div_cancel_left₀ _ rp.ne', Real.mul_rpow mp.le rp.le]
  rw [Real.rpow_add rp,Real.rpow_one]
  calc
    _ ≤ D*(M^η*R^η)*R*(A*planeHeight (LinearMap.ker Z)) := by gcongr
    _ = _ := by ring

end DimensionGrowth
