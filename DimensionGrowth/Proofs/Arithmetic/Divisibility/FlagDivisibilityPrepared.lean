/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibilityHeights

/-! Passage from a bounded integral flag chart to distinct values of
the original quotient map. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n b : ℕ}

theorem flagChart_kernel {W D : Submodule k (Vec k n)} {q : Vec k n →ₗ[k] Vec k b}
    (fibres : ∀ x ∈ W, ∀ y ∈ W, q x = q y ↔ D.mkQ x = D.mkQ y) {x} (hx : x ∈ W)
    (zero : q x = 0) : x ∈ D := by
  have eq := (fibres x hx 0 W.zero_mem).mp (zero.trans q.map_zero.symm)
  simpa only [map_zero,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] using eq

theorem flagLift_linearValue {W D : Submodule k (Vec k n)} (y : Module.Dual k (Vec k n))
    (dker : D ≤ LinearMap.ker y) (q : Vec k n →ₗ[k] Vec k b)
    (ker : ∀ x ∈ W, q x = 0 → x ∈ D) (L : Vec k b →ₗ[k] Vec k n)
    (into : ∀ z, L z ∈ W) {c : k} (lift : ∀ z, q (L z) = c • z) {x} (hx : x ∈ W) :
    y (L (q x)) = c * y x := by
  have dy : y (L (q x) - c • x) = 0 := dker (ker _ (W.sub_mem (into _) (W.smul_mem _ hx))
    (by rw [map_sub,lift,map_smul,sub_self]))
  simpa only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] using dy

theorem flagChoosePivot {W D : Submodule k (Vec k n)} (y : Module.Dual k (Vec k n))
    (dker : D ≤ LinearMap.ker y) (crosses : ¬ W ≤ LinearMap.ker y)
    (q : Vec k n →ₗ[k] Vec k b) (ker : ∀ x ∈ W, q x = 0 → x ∈ D)
    (L : Vec k b →ₗ[k] Vec k n) (into : ∀ z, L z ∈ W) {c : k} (nz : c ≠ 0)
    (lift : ∀ z, q (L z) = c • z) : ∃ i, y (L (Pi.single i 1)) ≠ 0 := by
  classical
  by_contra! vanish
  have zero : y.comp L = 0 := (Pi.basisFun k (Fin b)).ext fun i ↦ by
    simpa only [Pi.basisFun_apply,LinearMap.comp_apply,LinearMap.zero_apply] using vanish i
  apply crosses
  intro x hx
  have h : y (L (q x)) = 0 := DFunLike.congr_fun zero (q x)
  exact (mul_eq_zero.mp ((flagLift_linearValue y dker q ker L into lift hx).symm.trans h)).resolve_left nz

/-- Counts a prepared flag chart in the actual quotient. The section
is only a section up to its scalar denominator; the divisor is read at
the original integral representative. -/
theorem flagPreparedQuotientCount (K : Type) [Field K] [NumberField K] (n b d : ℕ) (a η : ℝ)
    (ha : 1 ≤ a) (hη : 0 < η) : ∃ C > (0:ℝ), ∀ B ≥ (2:ℝ),
      ∀ (W D : Submodule K (Vec K n)) (P : Poly K n) (y : Module.Dual K (Vec K n))
        (q : Vec K n →ₗ[K] Vec K (b+1)) (L : Vec K (b+1) →ₗ[K] Vec K n) (c : K) (w : Vec ℝ (b+1)),
      D ≤ LinearMap.ker y → D ≤ LinearMap.ker q →
      (∀ x ∈ W, ∀ z ∈ W, q x = q z ↔ D.mkQ x = D.mkQ z) →
      c ≠ 0 → IsIntegral ℤ c → (∀ z, L z ∈ W) → (∀ z, q (L z) = c • z) →
      y (L (Pi.single 0 1)) ≠ 0 → P.IsHomogeneous d → (∀ e ∈ P.support, HouseBound (P.coeff e) (B^a)) →
      (∃ x ∈ W ⊓ LinearMap.ker y, eval x P ≠ 0) →
      (∀ x ∈ W ⊓ LinearMap.ker y, ∀ v ∈ D, eval (x+v) P = eval x P) →
      (∀ i, 1 ≤ w i ∧ w i ≤ B^a) → (∀ j, HouseBound (y (Pi.single j 1)) (B^a)) →
      (∀ i j, HouseBound (L (Pi.single i 1) j) (B^a)) →
      Set.MapsTo q (integralBox K n B) (rectBox fun i ↦ w i*B) →
      CardBound (D.mkQ '' {x | x ∈ W ∧ y x ≠ 0 ∧ x ∈ zeroBox P B}) (C*(∏ i, w i)*B^((b:ℝ)+η)) := by
  obtain ⟨p,hp,houses⟩ := flagDivisibilityHouseBounds K n b d a ha
  obtain ⟨C,hC,count⟩ := flagDivisorRectangularCount K b d p η hp hη
  refine ⟨C,hC,?_⟩
  intro B hB W D P y q L c w dker qker fibres nc ic into lift pivot hom coeff proper invariant width rows cols box
  let u := L (Pi.single 0 1)
  let E := linearPullback ((flagTransverseMap y u).comp (L.comp flagTailLift)) P
  let l := c⁻¹ • y.comp L
  let X := {x | x ∈ W ∧ y x ≠ 0 ∧ x ∈ zeroBox P B}
  let S := q '' X
  have ker (x) (hx : x ∈ W) := flagChart_kernel fibres hx
  obtain ⟨hE,nE,values⟩ := flagDivisibility_numerator y P hom dker proper invariant q ker L into c nc lift pivot
  obtain ⟨yu,yx,eh⟩ := houses B hB P w y L hom coeff width rows cols
  have lp : l (Pi.single 0 1) ≠ 0 := mul_ne_zero (inv_ne_zero nc) pivot
  have actual (x) (hx : x ∈ W) : l (q x) = y x := by
    change c⁻¹ * y (L (q x)) = _
    rw [flagLift_linearValue y dker q ker L into lift hx,inv_mul_cancel_left₀ nc]
  have bound := count B hB w S E l (fun i ↦ (width i).1) (by rintro _ ⟨x,hx,rfl⟩; exact box hx.2.2.1)
    nE hE.totalDegree_le lp eh (by
      rintro _ ⟨x,hx,rfl⟩
      rw [actual x hx.1]
      have original := flagDivisibility_originalIntegral P hom (fun e he ↦ (coeff e he).1) y u x
        (fun i ↦ (cols 0 i).1) hx.2.2.1.1 yu.1 (yx x hx.2.2.1).1 hx.2.1 hx.2.2.2
      refine ⟨hx.2.1,yx x hx.2.2.1,?_⟩
      rw [show eval (Fin.tail (q x)) E = _ from values x hx.1,mul_div_assoc]
      exact (ic.pow d).mul original)
  let f := D.liftQ q qker
  have maps : Set.MapsTo f (D.mkQ '' X) S := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,rfl⟩
  have inj : Set.InjOn f (D.mkQ '' X) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩ equal
    exact (fibres x hx.1 z hz.1).mp equal
  exact ⟨Set.Finite.of_injOn maps inj bound.1,
    (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn f maps inj bound.1)).trans bound.2⟩

end DimensionGrowth
