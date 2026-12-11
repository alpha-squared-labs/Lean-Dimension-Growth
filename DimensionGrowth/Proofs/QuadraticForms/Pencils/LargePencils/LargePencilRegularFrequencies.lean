/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilSmallRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilFrequencyCoordinates
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalAmplitude
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilFrequencySupports
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPairTrace
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPolynomials

/-! Fourier estimates in the two normal directions at a regular centre
with both original endpoints. Scalars and tangent frequencies may vary
on the same bounded family. -/
public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.Pencil

/-- At width m, outside codimension j in each original scalar slice,
the two normal frequencies contribute an exponent of (j+1)/2.
Together with the m-dimensional Gauss factor these are the ordinary
rows needed at widths seven and eight. -/
theorem smallPairExceptional_of_normalFrequencies (frequency : ∀ b,normalFrequencyBounds b)
    (m j : ℕ) (pos : 1≤j) (two : j≤2) :
    smallPairExceptional m j ((m:ℝ)/2+((j:ℝ)+1)/2) := by
  obtain ⟨b,size⟩ := normalInverseTwists_size (normalBaseArity m) (6*m+30)
  obtain ⟨B,p,C,cp,control⟩ := frequency b
  refine ⟨C,(((m+2)+(m+2))+2)+B,max 3 p,cp.le,?_⟩
  intro k _ _ large P F ψ nt geo _ _ model
  have ch : 3<ringChar k := (le_max_left ..).trans_lt large
  have nz (i : ℕ) (ipos : 0 < i) (hi : i≤3) : (i:k)≠0 := fun h ↦
    (hi.trans_lt ch).not_ge (Nat.le_of_dvd ipos ((ringChar.spec k i).mp h))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  let T := normalInverseTwists (normalScalar k m) (pencilPolynomial P).det (normalEndpointMask P) (normalPlanePolynomial F P)
  obtain ⟨d₁,d₂,d₃,d₄⟩ := normalPlanePolynomial_degrees P geo.1.totalDegree_le
  obtain ⟨E,ec,slice,bound⟩ := control k ((le_max_right ..).trans_lt large) _ _ T ψ nt
    (size k _ _ _ _ d₁ d₂ d₃ d₄) (normalInverseTwists_finite _ _ _ _) (normalInverseTwists_dim _ _ _ _) j pos two
  obtain ⟨jointBound,slices⟩ := normalScalarFibre_support two E ec slice
  refine ⟨normalScalarFibre E,jointBound,slices,?_⟩
  intro z a _ off
  by_cases live : a 0*a 1*(a 0+a 1)≠0
  · apply regularPairTerm_of_normalBound ψ nt (by omega) geo.1 P model (front z) (back z) a live
    have low := bound _ (mt (normalScalarFibre_grid E z a).mpr off)
    have eq := normalPair_planeTrace P F ψ a (front z) (back z) (mul_ne_zero_iff.mp live).2
    apply (congrArg (fun s : ℂ ↦ ‖s‖) eq).symm.le.trans
    simpa only [normalParameter] using low
  · unfold regularPairTerm
    rw [ite_eq_right live,norm_zero]
    exact mul_nonneg cp.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end DimensionGrowth.Pencil
