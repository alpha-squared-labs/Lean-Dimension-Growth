/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Divisors.CurveCofiniteAbel
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurvePrincipalDegree

/-! The cofinite Abel criterion for the normalized compact Kummer degree. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MonObj
open DimensionGrowth.GeometricGroup
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2 : k)] {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  (f : C ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 1 f]
  (dim : topologicalKrullDim C = 1)
  {U : Scheme.{0}} (j : U ⟶ C) [IsOpenImmersion j] [Finite {x : C // x ∉ Set.range j}]
  (J : Over (Spec (.of k))) [GrpObj J] [IsCommMonObj J] [IsIntegral J.left]
  [IsSeparated J.hom] [LocallyOfFiniteType J.hom] [QuasiCompact J.hom]
local notation "W" => WeilDivisor (closedPoints C)
local notation "prC" => ordinaryClosedPrincipalDivisor C dim
local notation "e" => smoothCurveCartierWeilEquiv f dim
/-- The normalized compact degree from a parameter group containing the
Abel classes on a cofinite open of the smooth geometric curve. -/
def compactDegreeOfCofiniteAbel
    (classes : Additive (Points J) →+ (W ⧸ (prC).range))
    (o : closedPoints C) (s : Finset (closedPoints C))
    (abel : ∀ x ∉ s, QuotientAddGroup.mk' (prC).range (WeilDivisor.pointDifference x o) ∈ classes.range) : compactCohomology j (constantModTwoModule U) 2 ≃+ ZMod 2 := by
  let principal_degree := properCurve_principalDivisor_degree f dim (fun x ↦ smoothCartier_closedPointDVR f x.val x.property)
  let deg := WeilDivisor.degree.comp (e).toAddMonoidHom
  have principal (a : Additive C.functionFieldˣ) : deg (principalEtaleCartierDivisor C a) = 0 := by
    change WeilDivisor.degree (e (principalEtaleCartierDivisor C a)) = 0
    exact (congrArg WeilDivisor.degree (smoothCurveCartierWeilEquiv_principalDivisor f dim a)).trans (principal_degree a)
  have one : deg ((e).symm (WeilDivisor.ofPoint o)) = 1 := by
    change WeilDivisor.degree (e ((e).symm _)) = 1
    rw [AddEquiv.apply_symm_apply,WeilDivisor.degree_ofPoint]
  refine geometricCompactCartierDegree f dim j deg principal one ?_ (twoUnit_of_base f)
  intro d hd
  obtain ⟨b,a,ha⟩ := ordinaryDegreeZero_divide_of_cofinite_Abel (f := f) (dim := dim) (J := J) principal_degree classes o s abel (e d) hd
  refine ⟨(e).symm b,a,(e).injective ?_⟩
  simpa only [map_add,map_nsmul,AddEquiv.apply_symm_apply,smoothCurveCartierWeilEquiv_principalDivisor] using ha

/-- The cofinite Abel trace sends the compact Kummer class of any Cartier
divisor to its total coefficient modulo two. -/
theorem compactDegreeOfCofiniteAbel_divisor
    (classes : Additive (Points J) →+ (W ⧸ (prC).range))
    (o : closedPoints C) (s : Finset (closedPoints C))
    (abel : ∀ x ∉ s, QuotientAddGroup.mk' (prC).range (WeilDivisor.pointDifference x o) ∈ classes.range)
    (d : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0) :
    compactDegreeOfCofiniteAbel f dim j J classes o s abel
      ((compactModTwoComparison k j f).symm (modTwoChernClass C (twoUnit_of_base f)
        (Sheaf.H.δ (etaleCartierSequence_shortExact C) 0 1 rfl d))) = (WeilDivisor.degree (e d) : ZMod 2) := by
  unfold compactDegreeOfCofiniteAbel
  apply geometricCompactCartierDegree_divisor

end DimensionGrowth.EtaleCompactSections
