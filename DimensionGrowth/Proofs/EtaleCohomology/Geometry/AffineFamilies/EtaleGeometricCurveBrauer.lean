/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveSectionSupport
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteGermComparison
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleSkyscraperGlobalSections
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierGenericStalk
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtalePuncturedCartierDegree

/-! On a geometric integral curve, a sheaf with zero generic stalk is
the sum of its closed stalks. Applied to the Cartier quotient, this gives
vanishing of the full second étale cohomology of the units. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] etaleAbelianCoproduct
variable {k : Type} [Field k] [IsAlgClosed k]

section ClosedStalks
variable {C : Scheme.{0}}
  (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f]

/-- The rational geometric point attached to each closed point. -/
abbrev curveClosedPoint (x : closedPoints C) := pointOfClosedPoint f x.val x.property

instance (x : closedPoints C) : IsClosedImmersion (curveClosedPoint f x) :=
  isClosedImmersion_of_comp_eq_id f _ (pointOfClosedPoint_comp f x.val x.property)

theorem curveClosedPoint_injective :
    Function.Injective fun x ↦ curveClosedPoint f x default :=
  fun x y h ↦ Subtype.ext (by simpa [curveClosedPoint] using h)

variable [IrreducibleSpace C] (dim : topologicalKrullDim C ≤ 1)
  (F : Sheaf C.smallEtaleTopology AddCommGrpCat.{0})
  (zero : IsZero ((Scheme.pointSmallEtale (geometricPoint (genericPoint C))).sheafFiber.obj F))
local notation "P" i:arg => Scheme.pointSmallEtale (curveClosedPoint f i)
local notation "D" => fun i ↦ (P i).skyscraperSheaf ((P i).sheafFiber.obj F)

/-- Canonical decomposition by closed-point germs on the entire small étale site. -/
def geometricCurveClosedStalkIso : F ≅ ∐ (D) := by
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian f
  apply finiteGermIso (curveClosedPoint f) (curveClosedPoint_injective f) F
  · intro U aff s
    exact curveSection_skyscraperGerms_finiteSupport F U dim zero _ (curveClosedPoint_injective f) s
  · intro x outside
    by_cases h : x = genericPoint C
    · subst x
      exact zero
    · let i : closedPoints C := ⟨x,curve_closedPoint_of_ne_generic dim h⟩
      exact (outside i (pointOfClosedPoint_apply f x i.property default).symm).elim

include f dim zero in
/-- A sheaf supported off the generic point of a quasi-compact geometric
curve has vanishing first étale cohomology, with arbitrary closed stalks. -/
theorem geometricCurveClosedStalks_H1 [CompactSpace C] : Subsingleton (Sheaf.H.{0} F 1) := by
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian f
  exact H1_vanishes_of_skyscraperSumIso _ _ (curveClosedPoint_injective f)
    (geometricCurveClosedStalkIso f dim F zero)

end ClosedStalks

section Cartier
variable {C : Scheme.{0}} [IsIntegral C] [CompactSpace C]
  (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f] (dim : topologicalKrullDim C = 1)

/-- A global Cartier divisor is a finite cycle of actual closed-point
Cartier germs. This description also applies to singular integral curves. -/
def geometricCurveCartierCycles :
    Sheaf.H.{0} (etaleCartierSequence C).X₃ 0 ≃+
      DirectSum (closedPoints C) (fun x ↦
        ↑(((Scheme.pointSmallEtale (curveClosedPoint f x)).sheafFiber (A := AddCommGrpCat.{0})).obj (etaleCartierSequence C).X₃)) :=
  let F := (etaleCartierSequence C).X₃
  let e := geometricCurveClosedStalkIso f dim.le F (etaleCartier_genericStalk_isZero C)
  ((Sheaf.functorH.{0} C.smallEtaleTopology 0).mapIso e).addCommGroupIsoToAddEquiv.trans
    (skyscraperSumGlobalCycles (curveClosedPoint f) _ (curveClosedPoint_injective f))

include f dim in
/-- First cohomology of the actual étale Cartier divisor sheaf vanishes. -/
theorem geometricCurveCartier_H1 :
    Subsingleton (Sheaf.H.{0} (etaleCartierSequence C).X₃ 1) :=
  geometricCurveClosedStalks_H1 f dim.le _ (etaleCartier_genericStalk_isZero C)

include f dim in
/-- Cohomological Tsen on the curve itself, in every characteristic. -/
theorem geometricCurve_units_H2 : Subsingleton (Sheaf.H.{0} (etaleUnits C) 2) :=
  have := geometricCurveCartier_H1 f dim
  (geometricCartierBrauerEquiv f dim).symm.injective.subsingleton

variable {U : Scheme.{0}} (j : U ⟶ C) [IsOpenImmersion j] [Finite {x : C // x ∉ Set.range j}]
  (deg : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0 →+ ℤ)
  (principal : ∀ a, deg (principalEtaleCartierDivisor C a) = 0)
  {p : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0} (one : deg p = 1)
  (parity : ∀ d, deg d = 0 → ∃ (e : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0)
    (a : Additive C.functionFieldˣ), d = 2 • e + principalEtaleCartierDivisor C a)
  (two : IsUnit (2 : Γ(C,⊤)))

/-- The normalized trace for a finitely punctured component now requires
only divisor degree and divisibility in degree zero. -/
def geometricCompactCartierDegree : compactCohomology j (constantModTwoModule U) 2 ≃+ ZMod 2 :=
  compactDegreeOfCartier k j f dim deg principal one parity
    (fun a _ ↦ (geometricCurveCartier_H1 f dim).elim a 0) two

theorem geometricCompactCartierDegree_divisor (d : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0) :
    geometricCompactCartierDegree f dim j deg principal one parity two
      ((compactModTwoComparison k j f).symm (modTwoChernClass C two
        (Sheaf.H.δ (etaleCartierSequence_shortExact C) 0 1 rfl d))) = (deg d : ZMod 2) :=
  compactDegreeOfCartier_divisor k j f dim deg principal one parity _ two d

end Cartier
end DimensionGrowth.EtaleCompactSections
