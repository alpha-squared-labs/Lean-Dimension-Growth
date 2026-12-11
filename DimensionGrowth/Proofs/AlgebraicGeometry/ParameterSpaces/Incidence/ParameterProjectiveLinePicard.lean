/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.ParameterProjectiveLineCharts
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleAffinePIDPicard
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurvePrincipalDegree

/-! The integral étale Picard degree on the binary projective line. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections.ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [IsAlgClosed k]
local notation "ProjLine" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)
local notation "hDim" => lineDimension k
local instance (priority := 3000) : IsIntegral ProjLine := lineIntegral k
local instance (priority := 3000) : IsProper (lineBase k) := lineProper k
local instance (priority := 3000) : SmoothOfRelativeDimension 1 (lineBase k) := lineSmooth k
local instance (priority := 3000) : LocallyOfFiniteType (lineBase k) := (lineProper k).toLocallyOfFiniteType
private theorem properQuasiCompact {X Y : Scheme} {f : X ⟶ Y} [IsProper f] : QuasiCompact f := inferInstance
local instance (priority := 3000) : QuasiCompact (lineBase k) := properQuasiCompact
local instance : IsNoetherian ProjLine := by
  have := LocallyOfFiniteType.isLocallyNoetherian (lineBase k)
  have := QuasiCompact.compactSpace_of_compactSpace (lineBase k)
  exact {}
local notation "princ" => ordinaryClosedPrincipalDivisor ProjLine hDim
local notation "divs" => smoothCurveCartierWeilEquiv (lineBase k) hDim

/-- A divisor on the binary projective line is principal exactly when the
sum of its closed-point coefficients is zero. -/
theorem principal_iff_degree_zero (D : WeilDivisor (closedPoints ProjLine)) :
    (∃ a, princ a = D) ↔ WeilDivisor.degree D = 0 := by
  have prod := properCurve_principalDivisor_degree (lineBase k) hDim
    (fun x ↦ smoothCartier_closedPointDVR (lineBase k) x.val x.property)
  constructor
  · rintro ⟨a,rfl⟩
    exact prod a
  · intro hz
    let o := infinityClosedPoint k
    have off (x : ProjLine) : x ∈ Set.range (parameterLineChart k) ↔ x ≠ o.val :=
      (not_iff_not.mp (by simpa [o,infinityClosedPoint] using notMem_parameterLineChart_iff k x))
    have dimA : topologicalKrullDim (Spec (.of (Polynomial k))) = 1 := (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (Polynomial k)).trans
      (IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField k))
    exact pidChart_degreeZero_principal dimA (lineBase k) (parameterLineChart k) o off hDim prod D hz

/-- The ordinary divisor presentation identifies the actual étale Picard
group of the binary projective line with the integers. -/
def etalePicardDegreeEquiv : Sheaf.H.{0} (etaleUnits ProjLine) 1 ≃+ ℤ := by
  have eq : (princ).range = (WeilDivisor.degree (X := closedPoints ProjLine)).ker :=
    AddSubgroup.ext (fun d ↦ principal_iff_degree_zero k d)
  have : Nonempty (closedPoints ProjLine) := ⟨infinityClosedPoint k⟩
  exact (smoothCurveWeilClassEtalePicard (lineBase k) hDim).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq eq).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective WeilDivisor.degree WeilDivisor.degree_surjective))

/-- On the class of a Cartier divisor the integer isomorphism gives its
ordinary Weil degree; in particular the class of infinity has degree one. -/
theorem etalePicardDegreeEquiv_divisor (d : Sheaf.H.{0} (etaleCartierSequence ProjLine).X₃ 0) :
    etalePicardDegreeEquiv k (Sheaf.H.δ (etaleCartierSequence_shortExact ProjLine) 0 1 rfl d) =
      WeilDivisor.degree (divs d) := by
  rw [← smoothCurveWeilClassEtalePicard_divisor (lineBase k) hDim d]
  unfold etalePicardDegreeEquiv
  rw [AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  rfl

end DimensionGrowth.EtaleCompactSections.ParameterProjectiveLine
