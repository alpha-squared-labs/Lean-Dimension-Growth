/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayScaleMask

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRayScalars
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightScaleEndpoints
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.EffectiveCoordinateSection
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilRadicalRanks
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen

/-! The simultaneous endpoint mask excludes boundedly many ratios on
each nonzero reciprocal-scale fibre, including rays of maximal rank on
which all common-radical outputs vanish. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] {N m : ℕ}

@[expose] def rayDivisor (P : Pencil k N) (e : ℕ) : Prop := ∃ D : Poly k 2,
  D.IsHomogeneous e ∧ D≠0 ∧ ∀ v,eval v D≠0 → regularDirection P v

theorem rayDivisor_of_active (P : Pencil k N) (width : m+finrank k P.commonRadical=N)
    (peak : ∃ t : Vec k 2,(P.matrix t).rank=m) (active : ∃ a∈P.commonRadical,radicalOutput P a≠0) :
    rayDivisor P (m+2) := by
  obtain ⟨p,rk⟩ := peak
  obtain ⟨D,hom,nz,cut⟩ := regularDirectionMinor P p rk width
  obtain ⟨a,ha,nb⟩ := active
  refine ⟨D*radicalOutput P a,hom.mul (output_hom P a),mul_ne_zero nz nb,?_⟩
  intro v good
  rw [map_mul,mul_ne_zero_iff] at good
  exact ⟨cut _ good.1,a,ha,good.2⟩

theorem rayScaleExcluded [Fintype k] (P : Pencil k N) (div : rayDivisor P m) (q p : Vec k 2)
    (apart : q 0*p 1-q 1*p 0≠0) (u s : k) (nu : u≠0) (ns : s≠0) :
    (movingScaleExcluded u (fun r x ↦ rayEnds P p r (x • q)) s).card≤2*m+6 := by
  simpa only [maskedDeletedOneRay_regular,fixedDeletedRay,rayEnds] using MaskedRay.rayScaleExcluded (regularEndpointOpen P) div q p apart u s nu ns

end DimensionGrowth.RegularRadical
