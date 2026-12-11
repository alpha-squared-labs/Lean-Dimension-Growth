/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalDifferences
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFibreDifferences
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.LineCount
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames

/-! The rank of the span of actual differences is constant on each
occupied quotient class. Count the classes of rank at most two at the
height of the full singular space in nine coordinates. -/
public noncomputable section
open Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

@[expose] def quotientFibreSpan (S : Submodule k (Vec k n)) (Y : Set (Vec k n)) (p : Vec k n) :=
  originalDifferenceSpan {x ∈ Y | S.mkQ x = S.mkQ p} p

theorem quotientFibreSpan_eq (S : Submodule k (Vec k n)) {Y : Set (Vec k n)} {p w : Vec k n}
    (hp : p ∈ Y) (hw : w ∈ Y) (same : S.mkQ p = S.mkQ w) :
    quotientFibreSpan S Y p = quotientFibreSpan S Y w := by
  have incl (a b : Vec k n) (ha : a ∈ Y) (eq : S.mkQ a = S.mkQ b) :
      quotientFibreSpan S Y a ≤ quotientFibreSpan S Y b := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,⟨hv,va⟩,rfl⟩
    have diff (x) (hx : x ∈ Y) (xb : S.mkQ x = S.mkQ b) :
        x-b ∈ quotientFibreSpan S Y b := Submodule.subset_span ⟨x,⟨hx,xb⟩,rfl⟩
    change v-a ∈ quotientFibreSpan S Y b
    simpa only [sub_sub_sub_cancel_right] using
      (quotientFibreSpan S Y b).sub_mem (diff v hv (va.trans eq)) (diff a ha eq)
  exact le_antisymm (incl p w hp same) (incl w p hw same.symm)

theorem sevenfold_smallDifference_count (K : Type) [Field K] [NumberField K] (A : ℝ) (ha : 1≤A) :
    ∃ C > (0:ℝ), ∀ (S : Submodule K (Vec K 9)) (Y : Set (Vec K 9)) (B : ℝ),
      finrank K S = 6 → 1 ≤ B → planeHeight S ≤ A*B^(248/225:ℝ) → Y ⊆ integralBox K 9 B →
      CardBound {p ∈ Y | finrank K (quotientFibreSpan S Y p) ≤ 2} (C*B^7) := by
  classical
  obtain ⟨c,hc,images⟩ := smallRadical_quotientClasses K 9 3
  obtain ⟨d,hd,packing⟩ := latticeHeightAndPacking K 9
  refine ⟨c*A*d,by positivity,?_⟩
  intro S Y B dim big hs box
  have bp := zero_lt_one.trans_le big
  let X := {p ∈ Y | finrank K (quotientFibreSpan S Y p) ≤ 2}
  have ys := (images S B (by omega) big).subset (Set.image_mono (show X ⊆ integralBox K 9 B from fun _ h ↦ box h.1))
  let fibre (b : S.mkQ '' X) := {x ∈ X | S.mkQ x=b.val}
  have each (b : S.mkQ '' X) : CardBound (fibre b) (d*B^2) := by
    obtain ⟨p,hp,pb⟩ := b.property
    let L := quotientFibreSpan S Y p
    have count := (packing L).2 p B big
    refine (count.subset ?_).weaken ?_
    · rintro x ⟨hx,xb⟩
      exact ⟨Submodule.subset_span ⟨x,⟨hx.1,xb.trans pb.symm⟩,rfl⟩,box hx.1⟩
    · apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hd)
      calc
        _ ≤ ∏ _ : Fin (finrank K L), B := by
          apply Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans (le_max_left ..))
          intro i _
          exact max_le big (div_le_self bp.le (relMinimum_one_le L (by omega) i.isLt))
        _ = B^(finrank K L) := Fin.prod_const _ _
        _ ≤ B^2 := pow_le_pow_right₀ big hp.2
  have total := cardBound_of_set_cover ys X fibre
    (fun x hx ↦ ⟨⟨S.mkQ x,x,hx,rfl⟩,hx,rfl⟩) (by positivity) each
  apply total.weaken
  have h2 := hs.trans (mul_le_mul_of_nonneg_left
    (show B^(248/225:ℝ) ≤ B^2 by rw [← Real.rpow_ofNat B 2]; exact Real.rpow_le_rpow_of_exponent_le big (by norm_num))
    (zero_le_one.trans ha))
  calc
    c * planeHeight S * B^3 * (d*B^2) ≤ c*(A*B^2)*B^3*(d*B^2) := by gcongr
    _ = _ := by ring

end DimensionGrowth
