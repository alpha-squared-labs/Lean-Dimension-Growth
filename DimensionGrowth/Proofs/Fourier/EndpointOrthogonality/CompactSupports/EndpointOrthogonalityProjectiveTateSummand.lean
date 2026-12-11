/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySplitParameterCohomology
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineLineConstantFrobenius

/-! A split copy of the actual geometric Tate class on a parameterized
projective line. The comparison applies to every base with a rational
point and in particular to each nonempty locally finite type parameter. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K] (m : ℕ) (pos : 0 < m) (unit : (m : K) ≠ 0)
local notation "Ab" => AddCommGrpCat.{0}
local notation "Z" => AddCommGrpCat.of (ZMod m)
local notation "B" => Spec (.of K)
local notation "T" => standardLineProjectiveCompactification K
local notation "Const" X:arg => (constantSheaf (Scheme.smallEtaleTopology X) Ab).obj (Z)
local notation "H₂" X:arg => AddCommGrpCat.of (Sheaf.H.{0} (Const X) 2)

/-- Coordinates of the untwisted projective Tate class over the geometric
coefficient field. The coordinate choice is a primitive root of unity. -/
@[no_expose] def projectiveTate_constantTrace : H₂ (T).Xbar ≅ Z :=
  (Sheaf.functorH.{0} (T).Xbar.smallEtaleTopology 2).mapIso
    (cyclicTateSheafIso (lineBase K) m pos unit) ≪≫
    (projectiveLineKummerTrace K m pos unit).toAddCommGrpIso

variable {S : Scheme.{0}} (g : S ⟶ Spec (.of K))
local notation "P" => pullback (T).p g

/-- A section of the parameter induces a retraction onto a cyclic Tate
summand in degree two of the entire relative projective line. -/
@[no_expose] def projectiveTate_baseChangeRetract (s : Spec (.of K) ⟶ S) (w : s ≫ g = 𝟙 _) :
    Retract (Z) (H₂ (P)) := by
  let t : (T).Xbar ⟶ P := pullback.lift (𝟙 (T).Xbar) ((T).p ≫ s) (by simp [w])
  exact (Retract.ofIso (projectiveTate_constantTrace K m pos unit).symm).trans
    (splitParameter_constantRetract (pullback.fst (T).p g) t (pullback.lift_fst ..) (Z) 2)

include pos unit in
/-- A nonempty locally finite type base over the algebraically closed field
has a rational closed point, so the Tate summand exists throughout this class. -/
theorem projectiveTate_locallyFiniteType [LocallyOfFiniteType g] [Nonempty S] :
    Nonempty (Retract (Z) (H₂ (P))) := by
  have : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace g
  obtain ⟨x,_,hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty : (Set.univ : Set S).Nonempty) isOpen_univ.isLocallyClosed
  exact ⟨projectiveTate_baseChangeRetract K m pos unit g (pointOfClosedPoint g x hx)
    (pointOfClosedPoint_comp g x hx)⟩

end DimensionGrowth.EndpointOrthogonality
