/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Divisors.CurveDivisorMoving
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierSmoothCurveOrder
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleJacobianDegree
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperCurveProductFormula

/-! Moving Weil divisors and testing the Abel classes on a cofinite open
of a smooth curve, with principal divisors defined by its ordinary orders. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace MonObj
open DimensionGrowth.GeometricGroup DimensionGrowth.DivisorMoving
open TauCeti.AlgebraicGeometry (WeilDivisor)

namespace DimensionGrowth.EtaleCompactSections

variable {k : Type} [Field k] {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  (f : C ⟶ Spec (.of k)) [IsSeparated f] [SmoothOfRelativeDimension 1 f]
  (dim : topologicalKrullDim C = 1)
local notation "W" => WeilDivisor (closedPoints C)
local notation "p" => ordinaryClosedPrincipalDivisor C dim

include f in
/-- A rational function moves any divisor on a smooth separated curve
away from every point in a prescribed finite set. -/
theorem ordinaryClosedDivisor_move (D : W) (s : Finset (closedPoints C)) :
    ∃ a : Additive C.functionFieldˣ, Disjoint (D + p a).support s := by
  have : C.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  let (x : s) : IsDiscreteValuationRing (C.presheaf.stalk x.val.val) :=
    smoothCartier_closedPointDVR f x.val.val x.val.property
  exact exists_principal_move p (ordinaryClosedPrincipalDivisor_coeff C dim) D s

variable [IsAlgClosed k] [NeZero (2 : k)]
  (J : Over (Spec (.of k))) [GrpObj J] [IsCommMonObj J] [IsIntegral J.left]
  [IsSeparated J.hom] [LocallyOfFiniteType J.hom] [QuasiCompact J.hom]

include f in
/-- To halve degree-zero divisors modulo principal divisors, a homomorphism
from the points of a geometric group only has to hit the Abel classes outside
a finite set. Moving divisors puts every degree-zero class in its image. -/
theorem ordinaryDegreeZero_divide_of_cofinite_Abel
    (principal_degree : ∀ a, WeilDivisor.degree (p a) = 0)
    (classes : Additive (Points J) →+ (W ⧸ (p).range))
    (o : closedPoints C) (s : Finset (closedPoints C))
    (abel : ∀ x ∉ s, QuotientAddGroup.mk' (p).range (WeilDivisor.pointDifference x o) ∈ classes.range)
    (D : W) (hD : WeilDivisor.degree D = 0) : ∃ (E : W) (a : Additive C.functionFieldˣ), D = 2 • E + p a := by
  have : C.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  let (x : s) : IsDiscreteValuationRing (C.presheaf.stalk x.val.val) :=
    smoothCartier_closedPointDVR f x.val.val x.val.property
  let q := QuotientAddGroup.mk' (p).range
  have zero_princ (a) : q (p a) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨a,rfl⟩
  obtain ⟨P,hP⟩ := degreeZero_mem_of_cofinite_pointDifferences p (ordinaryClosedPrincipalDivisor_coeff C dim)
    q classes.range zero_princ principal_degree o s abel D hD
  obtain ⟨Q,hQ⟩ := square_points_surjective J P.toMul
  have half : (2 : ℕ) • Additive.ofMul Q = P := congrArg Additive.ofMul hQ
  obtain ⟨E,hE⟩ := QuotientAddGroup.mk'_surjective (p).range (classes (Additive.ofMul Q))
  have eq : q (D - (2 : ℕ) • E) = 0 := by
    rw [map_sub,map_nsmul,hE,← map_nsmul,half,hP,sub_self]
  obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp eq
  exact ⟨E,a,by rw [ha]; abel⟩

end DimensionGrowth.EtaleCompactSections
