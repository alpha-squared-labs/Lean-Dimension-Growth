/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.NormalSum
public import DimensionGrowth.Sharp.CubicResidual
import Mathlib.Tactic

/-! A section without a regularity certificate still carries the ordinary
cubic estimate whenever it is geometrically integral. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth.SharpNormal
open SharpQuartic SharpCaps

def ordinary (K : Type) [Field K] [NumberField K] (r : ℕ) (p q : ℝ) : Prop :=
  ∃ A > (0:ℝ), ∀ F : Poly K r, geoForm 3 F → ∀ B L : ℝ, 2 ≤ B → 0 < L →
    ∀ S ⊆ atHeight (hypersurface F) B, cap F S 2 (cubeCap L) →
    CardBound S (A*(B^p + L*B^q))

theorem uncertified (K : Type) [Field K] [NumberField K] (r : ℕ) (hr : 4 ≤ r)
    (p q a b E : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (pa : p+1 ≤ a) (qb : q+1 ≤ b)
    (he : 1 ≤ E) (prev : ordinary K r p q) :
    ∃ A > (0:ℝ), ∀ F : Poly K (r+1), geoForm 3 F → regular (geometric F) →
      ∀ B L : ℝ, 2 ≤ B → 0 < L → ∀ S ⊆ atHeight (hypersurface F) B, cap F S 2 (cubeCap L) →
      CardBound {x ∈ S | ∃ U : Submodule K (Vec K (r+1)), finrank K U = r ∧
        planeHeight U ≤ E*B^(1/(r:ℝ)) ∧ ¬stable (geometric F) (baseSpace U) ∧
        ¬SharpPencil.bad F 3 U ∧ x ∈ linearPoints U} (A*(B^a + L*B^b)) := by
  obtain ⟨c,hc,heights⟩ := scaleHeight K r (by omega) E he
  obtain ⟨M,hm,count⟩ := Result.cubicRegularHyperplanes K r hr
  obtain ⟨A,ha,upper⟩ := prev
  have ep := zero_lt_one.trans_le he
  let D := c^p+c^q
  have dp : 0 < D := by dsimp [D]; positivity
  refine ⟨M*E^r*A*D,by positivity,?_⟩
  intro F geo reg B L hb hl S inc cl
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let R := E*B^(1/(r:ℝ))
  have high : 1 ≤ R := one_le_mul_of_one_le_of_one_le he (Real.one_le_rpow bo (by positivity))
  let T := {U : Submodule K (Vec K (r+1)) | finrank K U = r ∧ planeHeight U ≤ R ∧
    ¬stable (geometric F) (baseSpace U) ∧ ¬SharpPencil.bad F 3 U}
  have size : CardBound T (M*R^r) := (count F geo reg R high).subset
    (fun _ h ↦ ⟨h.1,h.2.1,h.2.2.1⟩)
  let X (i : T) := S ∩ linearPoints i.val
  have each (i : T) : CardBound (X i) (A*(D*B^p + L*(D*B^q))) := by
    obtain ⟨dim,small,_,good⟩ := i.property
    obtain ⟨large,w,ht⟩ := heights B bo i.val dim small
    refine frameTransfer bp hc F geo S inc cl cl i.val dim (by omega) good w ht ?_
    intro G hG Y sub capY _
    refine (upper G hG _ L large hl Y sub capY).weaken (mul_le_mul_of_nonneg_left ?_ ha.le)
    have h (e : ℝ) (ne : 0 ≤ e) (le : c^e ≤ D) :
        (c*B/relMinimum i.val 1)^e ≤ D*B^e := by
      have one := relMinimum_one_le i.val le_rfl (show 1 ≤ finrank K i.val by omega)
      have pos := zero_lt_one.trans_le one
      refine (Real.rpow_le_rpow (by positivity) (div_le_self (by positivity) one) ne).trans ?_
      rw [Real.mul_rpow hc.le bp.le]
      exact mul_le_mul_of_nonneg_right le (by positivity)
    exact add_le_add (h p hp (le_add_of_nonneg_right (by positivity)))
      (mul_le_mul_of_nonneg_left (h q hq (le_add_of_nonneg_left (by positivity))) hl.le)
  have all := cardBound_of_set_cover size (⋃ i, X i) X (fun _ h ↦ Set.mem_iUnion.mp h)
    (by positivity : 0 ≤ A*(D*B^p + L*(D*B^q))) each
  refine (all.subset ?_).weaken ?_
  · rintro x ⟨hx,U,dim,small,no,good,hit⟩
    exact Set.mem_iUnion.mpr ⟨⟨U,dim,small,no,good⟩,hx,hit⟩
  have rp : (r:ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have eq : R^r = E^r*B := by
    dsimp only [R]
    rw [mul_pow,←Real.rpow_mul_natCast bp.le,one_div,inv_mul_cancel₀ rp,Real.rpow_one]
  rw [eq]
  calc
    _ = M*E^r*A*D*(B^(p+1) + L*B^(q+1)) := by
      rw [Real.rpow_add_one bp.ne',Real.rpow_add_one bp.ne']; ring
    _ ≤ _ := by gcongr

end DimensionGrowth.SharpNormal
