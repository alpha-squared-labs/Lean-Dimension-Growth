/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineLineTateTrace
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProjectiveTatePullback
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactPullback
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilConstantFieldAction

/-! On the actual compact degree-two cohomology with roots-of-unity
coefficients, the geometric Frobenius of the affine line fixes every class. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine FixedSquareEllipticOpen
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K]
local notation "Ab" => AddCommGrpCat.{0}
local notation "P" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
local notation "j" => parameterLineChart K
local instance (priority := 3000) : IsProper (lineBase K) := lineProper K
local instance (priority := 3000) : LocallyOfFiniteType (lineBase K) := (lineProper K).toLocallyOfFiniteType

theorem affineLineCompactRestriction_apply (G : Sheaf (P).smallEtaleTopology Ab) (d : ℕ)
    (z : compactCohomology (j) (openIntegralModel (j) G) (d+2)) :
    affineLineCompactRestriction K G d z = Sheaf.H.map (punctureInclusion (j) G) (d+2) z :=
  punctureRestrictionCompactEquiv_apply (j) G
    (fun _ : Unit ↦ curveClosedPoint (lineBase K) (infinityClosedPoint K))
    (fun _ _ _ ↦ Subsingleton.elim _ _) (fun x hx ↦ ⟨(),
      (pointOfClosedPoint_apply (lineBase K) _ (infinityClosedPoint K).property default).trans
        ((notMem_parameterLineChart_iff K x).mp hx).symm⟩) d z

variable (m : ℕ) (v : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≅
    Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)) (pres : ∀ x, x ∈ Set.range (parameterLineChart K) ↔
    v.hom x ∈ Set.range (parameterLineChart K))
local notation "F" => etaleRoots P m
local notation "c" => isoRestrictionConstant v Ab (AddCommGrpCat.of (ULift.{0} ℤ))

/-- Every automorphism preserving the affine chart fixes the twisted top class,
including automorphisms induced by the ground field. -/
theorem affineLineTatePullback_eq (pos : 0 < m) (nz : (m : K) ≠ 0)
    (z : affineLineTateGroup K m 2) :
    compactCohomologyPullback (j) v pres (F) (Iso.refl _) 2 z = z := by
  let e := affineLineCompactRestriction K (F) 0
  apply e.injective
  change affineLineCompactRestriction K (F) 0 _ = affineLineCompactRestriction K (F) 0 z
  have cmp := punctureInclusion_compactPullback (j) v pres (F) (Iso.refl _) 2 z
  rw [affineLineCompactRestriction_apply]
  refine cmp.trans ((Sheaf.H.map_id_apply _).trans ?_)
  rw [← affineLineCompactRestriction_apply K (F) 0]
  apply (projectiveLineKummerTrace K m pos nz).injective
  exact projectiveLineKummerTrace_pullback m pos K nz v _

variable (k : Type) [Field k] [Fintype k]
local notation "Fr" => pencilLineConstantIso (geometricConstantFrobenius k)

/-- Pullback along the concrete geometric Frobenius of the line with the canonical
Kummer coefficient comparison, in every cohomological degree. -/
def affineLineTateFrobenius (n : ℕ) :
    affineLineTateGroup (Alg k) m n →+ affineLineTateGroup (Alg k) m n :=
  compactCohomologyPullback (parameterLineChart (Alg k)) (Fr)
    (fun x ↦ (projectiveFieldMap_chart_mem (geometricConstantFrobenius k).toRingHom x).symm)
    (etaleRoots _ m) (Iso.refl _) n

/-- Geometric Frobenius is the identity on the genuine twisted compact degree two. -/
theorem affineLineTateFrobenius_eq (pos : 0 < m) (nz : (m : Alg k) ≠ 0)
    (z : affineLineTateGroup (Alg k) m 2) : affineLineTateFrobenius m k 2 z = z :=
  affineLineTatePullback_eq (Alg k) m _ _ pos nz z

end DimensionGrowth.EndpointOrthogonality
