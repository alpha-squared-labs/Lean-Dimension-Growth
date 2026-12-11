/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityKummerPowerTransition
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityTatePunctureCohomology

/-! Geometric compact degree two of the free affine line with its Tate coefficient
at every invertible modulus. The trace is compatible with power maps on the roots
of unity. All compact groups use the actual small étale extension by zero. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type) [Field K] [IsAlgClosed K]
local notation "P" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
local notation "j" => parameterLineChart K
local notation "F" m:arg => etaleRoots P m
local instance (priority := 3000) : IsProper (lineBase K) := lineProper K
local instance (priority := 3000) : LocallyOfFiniteType (lineBase K) := (lineProper K).toLocallyOfFiniteType

abbrev affineLineTateGroup (m d : ℕ) := compactCohomology (j) (openIntegralModel (j) (F m)) d

/-- The single point at infinity gives the compact-to-complete comparison for every
abelian sheaf in every degree at least two. -/
def affineLineCompactRestriction (G : Sheaf (P).smallEtaleTopology AddCommGrpCat.{0}) (d : ℕ) :
    compactCohomology (j) (openIntegralModel (j) G) (d+2) ≃+ Sheaf.H.{0} G (d+2) := by
  let p := fun _ : Unit ↦ curveClosedPoint (lineBase K) (infinityClosedPoint K)
  refine punctureRestrictionCompactEquiv (j) G p (fun _ _ _ ↦ Subsingleton.elim _ _) ?_ d
  intro x hx
  exact ⟨(),(pointOfClosedPoint_apply (lineBase K) _ (infinityClosedPoint K).property default).trans
    ((notMem_parameterLineChart_iff K x).mp hx).symm⟩

variable (m : ℕ) (pos : 0 < m) (nonzero : (m : K) ≠ 0)

/-- The compact trace `H²_c(A¹_K, μ_m) ≃ ℤ/m` over every algebraically closed field. -/
def affineLineTateTrace : affineLineTateGroup K m 2 ≃+ ZMod m :=
  (affineLineCompactRestriction K (F m) 0).trans (projectiveLineKummerTrace K m pos nonzero)

/-- A Picard class of degree one has trace one under compact comparison. -/
theorem affineLineTateTrace_chern (a : Sheaf.H.{0} (etaleUnits P) 1) :
    affineLineTateTrace K m pos nonzero ((affineLineCompactRestriction K (F m) 0).symm
      (Sheaf.H.δ (smallKummer_shortExact P m pos (lineOrderUnit K m nonzero)) 1 2 rfl a)) =
      ((etalePicardDegreeEquiv K) a : ZMod m) := by
  rw [affineLineTateTrace, AddEquiv.trans_apply, AddEquiv.apply_symm_apply, projectiveLineKummerTrace_chern]

/-- The map on compact cohomology induced by raising roots of unity to the `s`th power. -/
def affineLineTateReduction (s : ℕ) (d : ℕ) : affineLineTateGroup K (m*s) d →+ affineLineTateGroup K m d :=
  Sheaf.H.map (punctureCoefficientMap (j) (kummerPowerSequence P m s pos (lineOrderUnit K m nonzero)).τ₁) d

/-- At all divisible pairs of invertible orders, the actual map on compact cohomology
is ordinary reduction in trace coordinates. -/
theorem affineLineTateTrace_reduce (s : ℕ) (sp : 0 < s) (nz : ((m*s : ℕ) : K) ≠ 0)
    (x : affineLineTateGroup K (m*s) 2) :
    affineLineTateTrace K m pos nonzero (affineLineTateReduction K m pos nonzero s 2 x) =
      ZMod.castHom (dvd_mul_right m s) (ZMod m) (affineLineTateTrace K (m*s) (Nat.mul_pos pos sp) nz x) := by
  let r := (kummerPowerSequence P m s pos (lineOrderUnit K m nonzero)).τ₁
  have nat : affineLineCompactRestriction K (F m) 0 (affineLineTateReduction K m pos nonzero s 2 x) =
      Sheaf.H.map r 2 (affineLineCompactRestriction K (F (m*s)) 0 x) :=
    punctureRestrictionCompactEquiv_natural (j) (fun _ : Unit ↦ curveClosedPoint (lineBase K) (infinityClosedPoint K))
      (fun _ _ _ ↦ Subsingleton.elim _ _) (fun y hy ↦ ⟨(),
        (pointOfClosedPoint_apply (lineBase K) _ (infinityClosedPoint K).property default).trans
          ((notMem_parameterLineChart_iff K y).mp hy).symm⟩) r 0 x
  exact (congrArg (projectiveLineKummerTrace K m pos nonzero) nat).trans
    (projectiveLineKummerTrace_reduce m s pos K nonzero sp nz _)

end DimensionGrowth.EndpointOrthogonality
