/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveClassDegreeSplitting
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurvePrincipalDegree
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePicardOnePuncture
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleJacobianDegree

/-! The degree summand of compact mod-two cohomology of a geometric curve.
The complementary summand is ordinary degree-two cohomology after removing
one chosen point of the proper curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (WeilDivisor)
open DimensionGrowth.DivisorMoving
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "modTwo" A:arg => A ⧸ (nsmulAddMonoidHom (α := A) 2).range

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2 : k)]
  {C V U : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  (f : C ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 1 f] (dim : topologicalKrullDim C = 1)
  (j : U ⟶ C) [IsOpenImmersion j] [Finite {x : C // x ∉ Set.range j}]
  (i : V ⟶ C) [IsOpenImmersion i] [IsIntegral V] [IsNoetherian V] (o : closedPoints C)
  (outside : ∀ x : C, x ∈ Set.range i ↔ x ≠ o.val) (dimV : topologicalKrullDim V = 1)

/-- Recover mod-two Picard classes from the constant-sheaf second
cohomology of any integral geometric curve of finite type. -/
def geometricCurveModTwoPicard {Y : Scheme.{0}} [IsIntegral Y] [CompactSpace Y] (g : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType g] (dy : topologicalKrullDim Y = 1) :
    Sheaf.H.{0} (constantModTwoAbelian Y) 2 ≃+ modTwo (Sheaf.H.{0} (etaleUnits Y) 1) :=
  let two := twoUnit_of_base g
  let roots := (Sheaf.functorH.{0} Y.smallEtaleTopology 2).mapIso (etaleModTwoRootsIso Y two)
  roots.addCommGroupIsoToAddEquiv.trans (smallKummer_topEquiv Y 2 (by decide) two
    (fun b _ ↦ (geometricCurve_units_H2 g dy).elim b 0)).symm

theorem geometricCurveModTwoPicard_chern {Y : Scheme.{0}} [IsIntegral Y] [CompactSpace Y]
    (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g] (dy : topologicalKrullDim Y = 1)
    (z : Sheaf.H.{0} (etaleUnits Y) 1) :
    geometricCurveModTwoPicard g dy (modTwoChernClass Y (twoUnit_of_base g) z) = QuotientAddGroup.mk z := by
  let two := twoUnit_of_base g
  let roots := ((Sheaf.functorH.{0} Y.smallEtaleTopology 2).mapIso (etaleModTwoRootsIso Y two)).addCommGroupIsoToAddEquiv
  let h := smallKummer_topEquiv Y 2 (by decide) two (fun b _ ↦ (geometricCurve_units_H2 g dy).elim b 0)
  change h.symm (roots (roots.symm (h (QuotientAddGroup.mk z)))) = _
  rw [roots.apply_symm_apply,h.symm_apply_apply]

/-- The degree part always splits. The residual summand is ordinary H² of
the curve with one point removed, independent of the compact-support open. -/
def properCompactDegreeSplitting :
    compactCohomology j (constantModTwoModule U) 2 ≃+ Sheaf.H.{0} (constantModTwoAbelian V) 2 × ZMod 2 :=
  let p := ordinaryClosedPrincipalDivisor C dim
  let hp := properCurve_principalDivisor_degree f dim (fun x ↦ smoothCartier_closedPointDVR f x.val x.property)
  let w := (smoothCurveWeilClassEtalePicard f dim).symm.trans (weilClassPunctureDegree p hp o)
  let z := w.trans ((puncturedWeilClassEtalePicard f i o outside dim dimV).prodCongr (AddEquiv.refl ℤ))
  (compactModTwoComparison k j f).trans ((geometricCurveModTwoPicard f dim).trans
    (modTwoDegreeSplitting z (geometricCurveModTwoPicard (i ≫ f) dimV)))

/-- The second projection sends the compact Kummer class of every divisor
to its degree mod two. -/
theorem properCompactDegreeSplitting_divisor (d : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0) :
    (properCompactDegreeSplitting f dim j i o outside dimV ((compactModTwoComparison k j f).symm
      (modTwoChernClass C (twoUnit_of_base f) (Sheaf.H.δ (etaleCartierSequence_shortExact C) 0 1 rfl d)))).2 =
        (WeilDivisor.degree (smoothCurveCartierWeilEquiv f dim d) : ZMod 2) := by
  rw [← smoothCurveWeilClassEtalePicard_divisor f dim d]
  simp only [properCompactDegreeSplitting, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    geometricCurveModTwoPicard_chern, modTwoDegreeSplitting_mk_snd, AddEquiv.symm_apply_apply,
    weilClassPunctureDegree_mk]
  rfl

end DimensionGrowth.EtaleCompactSections
