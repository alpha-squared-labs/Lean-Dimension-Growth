/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.AffineBinaryConic
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionImages
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames

/-! A pivot-independent integral estimate for binary conics and a
quadratic exceptional equation for the invariant cubic section. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The critical numerator with the leading-square pivot removed. It
detects a nonzero value at the unique critical point when the binary
quadratic part is nondegenerate. -/
def binaryCriticalLevel {k : Type} [Field k] (q : Vec k 6) : k :=
  q 0*(q 4)^2-q 1*q 3*q 4+q 2*(q 3)^2+affineBinaryDiscriminant q*q 5

theorem affineBinaryCritical_eq_level {k : Type} [Field k] (q : Vec k 6) :
    affineBinaryCritical q = 4*q 0*binaryCriticalLevel q := by
  unfold affineBinaryCritical binaryCriticalLevel affineBinaryDiscriminant
  ring

/-- In the given two integral coordinates a smooth affine conic with
nondegenerate quadratic part costs O(B^η), even when neither diagonal
coefficient gives a pivot. A shear of size at most one keeps both
coordinates in a fixed enlargement of the original box. -/
theorem regularBinaryConic_anyPivot_boxCount (K : Type) [Field K] [NumberField K] (η : ℝ) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (q : Vec K 6) (B : ℝ), 2 ≤ B → affineBinaryDiscriminant q ≠ 0 →
      binaryCriticalLevel q ≠ 0 → CardBound (zeroBox (affineBinaryPolynomial q) B) (C*B^η) := by
  classical
  let R := (2:ℝ)^finrank ℚ K
  have oneR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have posR := zero_lt_one.trans_le oneR
  obtain ⟨c,pc,count⟩ := regularBinaryConic_boxCount K η hη
  refine ⟨c*R^η,mul_pos pc (Real.rpow_pos_of_pos posR _),?_⟩
  intro q B big disc level
  have bp : 0 < B := by linarith
  obtain ⟨s,small,pivot⟩ : ∃ s : K, (s = 0 ∨ s = 1 ∨ s = -1) ∧ q 0+q 1*s+q 2*s^2 ≠ 0 := by
    by_cases ha : q 0 ≠ 0
    · exact ⟨0,Or.inl rfl,by simpa using ha⟩
    by_cases plus : q 0+q 1+q 2 ≠ 0
    · exact ⟨1,Or.inr (Or.inl rfl),by simpa using plus⟩
    refine ⟨-1,Or.inr (Or.inr rfl),fun minus ↦ disc ?_⟩
    push Not at ha plus
    have cross : q 1 = 0 := by linear_combination (plus-minus)/2
    simp [affineBinaryDiscriminant,ha,cross]
  let q' : Vec K 6 := ![q 0+q 1*s+q 2*s^2,q 1+2*q 2*s,q 2,q 3+q 4*s,q 4,q 5]
  have ds : affineBinaryDiscriminant q' = affineBinaryDiscriminant q := by
    simp [q',affineBinaryDiscriminant]; ring
  have ls : binaryCriticalLevel q' = binaryCriticalLevel q := by
    simp [q',binaryCriticalLevel,affineBinaryDiscriminant]; ring
  have critical : affineBinaryCritical q' ≠ 0 := by
    rw [affineBinaryCritical_eq_level,ls]
    exact mul_ne_zero (mul_ne_zero (by norm_num) pivot) level
  let coord (v : Vec K 2) : Vec K 2 := ![v 0,v 1-s*v 0]
  have inj : Function.Injective coord := by
    intro v w he
    have e0 := congrFun he 0
    have e1 := congrFun he 1
    change v 0 = w 0 at e0
    change v 1-s*v 0 = w 1-s*w 0 at e1
    rw [e0] at e1
    funext i
    fin_cases i
    · exact e0
    · exact sub_left_inj.mp e1
  have bb : B ≤ R*B := le_mul_of_one_le_left bp.le oneR
  have pts := count q' (R*B) (big.trans bb) pivot (ds ▸ disc) critical
  let S := zeroBox (affineBinaryPolynomial q) B
  have maps : Set.MapsTo coord S (zeroBox (affineBinaryPolynomial q') (R*B)) := by
    intro v hv
    have x : integralWidth (v 0) B := ⟨hv.1.1 0,hv.1.2 0⟩
    have y : integralWidth (v 1) B := ⟨hv.1.1 1,hv.1.2 1⟩
    have neg : integralWidth (-(v 0)) B := ⟨x.1.neg,fun w ↦ by
      change w.val (-_)^_ ≤ B
      rw [w.val.map_neg]
      exact x.2 w⟩
    have sign : integralWidth (-(s*v 0)) B := by
      rcases small with rfl | rfl | rfl
      · exact ⟨by simpa using (isIntegral_zero (R := ℤ) (B := K)),fun w ↦ by simp [bp.le,Module.finrank_pos.ne']⟩
      · simpa using neg
      · simpa using x
    have entries (i) : integralWidth (coord v i) (R*B) := by
      fin_cases i
      · exact ⟨x.1,fun w ↦ (x.2 w).trans bb⟩
      · simpa [coord,sub_eq_add_neg] using integralWidth_add_same bp.le y sign
    refine ⟨⟨fun i ↦ (entries i).1,fun i ↦ (entries i).2⟩,?_⟩
    rw [affineBinaryPolynomial_eval]
    have orig := (affineBinaryPolynomial_eval q v).symm.trans hv.2
    calc
      _ = affineBinaryValue q (v 0) (v 1) := by simp [q',coord,affineBinaryValue]; ring
      _ = 0 := orig
  exact ⟨Set.Finite.of_injOn maps inj.injOn pts.1,(Nat.cast_le.mpr
    (Set.ncard_le_ncard_of_injOn coord maps inj.injOn pts.1)).trans (pts.2.trans_eq (by
      rw [Real.mul_rpow posR.le bp.le,mul_assoc]))⟩

end DimensionGrowth
