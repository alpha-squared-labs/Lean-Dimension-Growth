/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBaseWeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.LinearQuotientCount
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibilityGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldHeavyFibres
public import DimensionGrowth.Sharp.FibreLayers
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FivefoldHeavyFibres. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpHeavy

theorem localDistinguished (lattice : Claim.latticeMinima) (K : Type) [Field K] [NumberField K]
    (A M : ℝ) (hA : 1 ≤ A) (hM : 1 ≤ M) :
    ∃ C > (0:ℝ), ∀ (F : Poly K 9) (X : Set (Vec K 9)) (L : Vec K 9 →ₗ[K] Vec K 7) (w : Vec ℝ 7) (B : ℝ),
      Function.Surjective L → (∀ i, 0 ≤ w i) → 1 ≤ B → coeffHeight F ≤ B^(19/25:ℝ) →
      (L '' integralBox K 9 (M*B) ⊆ rectBox (fun i ↦ A*(M*B)*(A*coeffHeight F)^(w i))) →
      B ≤ relMinimum (LinearMap.ker L) 1 → X ⊆ integralBox K 9 (M*B) →
      CardBound {x ∈ X | distinguishedByFive (L '' X) w (L x)} (C*B^(69/10:ℝ)) := by
  obtain ⟨D,hD,fibres⟩ := longVertexFibreBounds lattice K 9
  let c := (Fintype.card (Fin 5 → Fin 7):ℝ)*((3:ℝ)^finrank ℚ K)^5
  have cp : 0 < c := by dsimp [c]; positivity
  let C := c*((A*M)^5*A^(5/2:ℝ))*(D*M^2)
  have ap := zero_lt_one.trans_le hA
  have mp := zero_lt_one.trans_le hM
  have dp := zero_lt_one.trans_le hD
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro F X L w B onto nonneg hB low frame long inBox
  have bp := zero_lt_one.trans_le hB
  let H := A*coeffHeight F
  let V := A*(M*B)
  let S := L '' X
  have ho : 1 ≤ H := one_le_mul_of_one_le_of_one_le hA (Height.one_le_mulHeight _)
  have vo : 1 ≤ V := one_le_mul_of_one_le_of_one_le hA (one_le_mul_of_one_le_of_one_le hM hB)
  have grid := fiveCoordinateImage_count K S w H V ho vo nonneg (by rintro _ ⟨x,hx,rfl⟩; exact frame ⟨x,inBox hx,rfl⟩)
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have counted := linearImageBox_by_fibres L onto
    (S := {x ∈ X | distinguishedByFive S w (L x)})
    (I := {y ∈ S | distinguishedByFive S w y}) (fun _ h ↦ inBox h.1)
    (fun x hx ↦ ⟨⟨x,hx.1,rfl⟩,hx.2⟩) grid (by positivity : 0 ≤ D*M^2)
    (fun z ↦ by simpa using fibres (LinearMap.ker L) 0 2 (by omega) z M B hM hB long)
  have saving : (coeffHeight F)^(5/2:ℝ) ≤ B^(19/10:ℝ) := calc
    _ ≤ (B^(19/25:ℝ))^(5/2:ℝ) := Real.rpow_le_rpow (Height.mulHeight_pos _).le low (by norm_num)
    _ = B^((19/25:ℝ)*(5/2)) := (Real.rpow_mul bp.le ..).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
  apply counted.weaken
  change c*(V^5*H^(5/2:ℝ))*(D*M^2) ≤ C*B^(69/10:ℝ)
  have h : H^(5/2:ℝ) ≤ A^(5/2:ℝ)*B^(19/10:ℝ) := by
    have hf : 0 ≤ coeffHeight F := (Height.mulHeight_pos _).le
    rw [show H = A*coeffHeight F from rfl,Real.mul_rpow ap.le hf]
    gcongr
  calc
    _ ≤ c*(V^5*(A^(5/2:ℝ)*B^(19/10:ℝ)))*(D*M^2) := by gcongr
    _ = _ := by dsimp only [C,V]; rw [show (69/10:ℝ) = 5+19/10 by norm_num,Real.rpow_add bp,Real.rpow_ofNat]; ring

end DimensionGrowth.SharpHeavy
