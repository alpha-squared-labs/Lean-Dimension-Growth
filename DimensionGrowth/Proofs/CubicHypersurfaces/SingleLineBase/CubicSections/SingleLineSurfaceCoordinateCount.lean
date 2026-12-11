/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareCoordinateSharp
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineSurfaceRemaining

/-! The four-output surface count after removing the cubics for which
three free coefficients of the binary square occur as original coordinates. -/
@[expose] public noncomputable section
namespace DimensionGrowth
namespace BinaryOutputCoordinates

/-- An original coordinate frame for a complete binary quadratic system,
with arbitrary ambient vertex and arbitrary other coefficients. -/
def hasOriginalSquare {k : Type} [Field k] {n : ℕ} (F : Poly k n) : Prop :=
  ∃ m,∃ h : n=(m+3)+3,frame (m:=m) (h ▸ F)

theorem hasOriginalSquare_sharp (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ hasOriginalSquare F) := by
  by_cases fits : 6≤n
  · have family (j : ℕ) (F : Poly K ((j+3)+3)) (h : hasOriginalSquare F) : frame (m:=j) F := by
      obtain ⟨l,eq,chart⟩ := h
      have e : l=j := by omega
      subst l
      exact chart
    obtain ⟨j,rfl⟩ : ∃ j,n=(j+3)+3 := ⟨n-6,by omega⟩
    obtain ⟨C,pos,count⟩ := allHeights_sharp K j
    exact ⟨C,pos,fun F geo B big h ↦ count F geo B big (family j F h)⟩
  · refine ⟨1,by norm_num,?_⟩
    rintro F geo B big ⟨m,h,_⟩
    omega

end BinaryOutputCoordinates

/-- Given `Claim.lineAndIsolatedPoints` and `Claim.fiveOutputsOneLine`, the sharp count on the two
surface shapes reduces to the cases outside the original square frames. -/
theorem singleLineSurfaceImage_iff_withoutOriginalSquare (finite : Claim.lineAndIsolatedPoints)
    (five : Claim.fiveOutputsOneLine) :
    Claim.singleLineSurfaceImage ↔ ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F _ ↦ singularCodim F 3 ∧
        geomNormal F 4 4 NormalForms.singleLineSurfaceShapes ∧ ¬BinaryOutputCoordinates.hasOriginalSquare F) := by
  rw [singleLineSurfaceImage_iff_surfaceShapes finite five]
  constructor
  · intro all K _ _ n
    obtain ⟨C,pos,count⟩ := all K n
    exact ⟨C,pos,fun F geo B big h ↦ count F geo B big ⟨h.1,h.2.1⟩⟩
  intro left K _ _ n
  obtain ⟨A,pA,openCount⟩ := left K n
  obtain ⟨D,pD,coord⟩ := BinaryOutputCoordinates.hasOriginalSquare_sharp K n
  refine ⟨max A D,pA.trans_le (le_max_left ..),?_⟩
  intro F geo B big h
  have pos : 0≤B^((n:ℝ)-2+0) := Real.rpow_nonneg (by linarith) _
  by_cases good : BinaryOutputCoordinates.hasOriginalSquare F
  · exact (coord F geo B big good).weaken (mul_le_mul_of_nonneg_right (le_max_right ..) pos)
  · exact (openCount F geo B big ⟨h.1,h.2,good⟩).weaken (mul_le_mul_of_nonneg_right (le_max_left ..) pos)

end DimensionGrowth
