/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.PuncturedDivisorClasses
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierOrdinaryDivisor

/-! Deleting one closed point identifies the degree-zero divisor classes of
a smooth geometric curve with the actual étale Picard group of the open. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (WeilDivisor)
open DimensionGrowth.DivisorMoving
namespace DimensionGrowth.EtaleCompactSections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {C U : Scheme.{0}}
  (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  (j : U ⟶ C) [IsOpenImmersion j] (o : closedPoints C)
  (outside : ∀ x : C, x ∈ Set.range j ↔ x ≠ o.val)

/-- The closed points of the open are all closed points except its
single omitted point. -/
def puncturedClosedPointsEquiv :
    closedPoints U ≃ {x : closedPoints C // x ≠ o} := by
  have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace f
  let m : closedPoints U → closedPoints C := fun x ↦ ⟨j x.val, j.closedPoints_subset_preimage_closedPoints x.property⟩
  let e : closedPoints U → {x : closedPoints C // x ≠ o} := fun x ↦
    ⟨m x,fun he ↦ (outside (j x.val)).mp ⟨x.val,rfl⟩ (congrArg Subtype.val he)⟩
  apply Equiv.ofBijective e
  constructor
  · intro x y h
    apply Subtype.ext
    apply j.isOpenEmbedding.injective
    exact congrArg (fun z : {x : closedPoints C // x ≠ o} ↦ z.val.val) h
  · rintro ⟨x,hx⟩
    obtain ⟨u,hu⟩ := (outside x.val).mpr (fun h ↦ hx (Subtype.ext h))
    have pre : j ⁻¹' {x.val} = {u} := by
      ext v
      change (j v = x.val) ↔ v = u
      rw [← hu,j.isOpenEmbedding.injective.eq_iff]
    have hc : IsClosed {u} := pre ▸ x.property.preimage j.continuous
    exact ⟨⟨u,hc⟩, Subtype.ext (Subtype.ext hu)⟩

variable [IsAlgClosed k] [IsIntegral C] [IsIntegral U] [IsNoetherian C] [IsNoetherian U]
  [SmoothOfRelativeDimension 1 f] (dimC : topologicalKrullDim C = 1) (dimU : topologicalKrullDim U = 1)
local notation "pC" => ordinaryClosedPrincipalDivisor C dimC
local notation "pU" => ordinaryClosedPrincipalDivisor U dimU

/-- The divisor class group on the punctured chart agrees with its actual
small étale Picard group, with rational function units identified by
restriction through the open immersion. -/
def puncturedWeilClassEtalePicard :
    (WeilDivisor {x : closedPoints C // x ≠ o} ⧸ ((restrictAway o).comp (pC)).range) ≃+
      Sheaf.H.{0} (etaleUnits U) 1 := by
  have : SmoothOfRelativeDimension 1 (j ≫ f) := by
    exact smoothOfRelativeDimension_comp (n := 0) (m := 1) j f
  let c := puncturedClosedPointsEquiv f j o outside
  let e := Finsupp.domCongr (M := ℤ) c.symm
  let r := (Units.mapEquiv (asIso j.functionFieldMap).commRingCatIsoToRingEquiv.toMulEquiv).toAdditive
  have comp (a : Additive C.functionFieldˣ) : e (restrictAway o (pC a)) = pU (r a) := by
    apply WeilDivisor.ext
    intro x
    have img : (c x).val.val = j x.val := rfl
    let y := (c x).val
    have dvrX : IsDiscreteValuationRing (C.presheaf.stalk (j x.val)) :=
      smoothCartier_closedPointDVR f _ (img ▸ y.property)
    have dvrU := smoothCartier_closedPointDVR (j ≫ f) x.val x.property
    have horder := cartierLocalOrder_open j x.val a
    let yC := curveClosedEquivCodimensionOne dimC y
    let xU := curveClosedEquivCodimensionOne dimU x
    have : IsDiscreteValuationRing (C.presheaf.stalk yC.val) := img.symm ▸ dvrX
    have : IsDiscreteValuationRing (U.presheaf.stalk xU.val) := dvrU
    change WeilDivisor.coeff (pC a) y = WeilDivisor.coeff (pU (r a)) x
    have hy := ordinaryCurveOrder_eq_cartierLocalOrder C yC a
    have hx := ordinaryCurveOrder_eq_cartierLocalOrder U xU (r a)
    rw [ordinaryClosedPrincipalDivisor_coeff,ordinaryClosedPrincipalDivisor_coeff]
    rw [WeilDivisor.OrderSystem.coeff_principalDivisor] at hy hx
    exact hy.trans (horder.symm.trans hx.symm)
  have hr : ((restrictAway o).comp (pC)).range.map e.toAddMonoidHom = (pU).range := by
    ext d
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨r a,(comp a).symm⟩
    · rintro ⟨a,rfl⟩
      refine ⟨_,⟨r.symm a,rfl⟩,?_⟩
      exact (comp _).trans (congrArg (pU) (r.apply_symm_apply a))
  exact (QuotientAddGroup.congr _ _ e hr).trans (smoothCurveWeilClassEtalePicard (j ≫ f) dimU)

/-- With the product formula, restriction to the complement of one point
identifies the degree-zero Weil classes of the full curve with H¹(U,Gₘ). -/
def degreeZeroWeilPuncturedEtalePicard
    (hp : ∀ a, WeilDivisor.degree (pC a) = 0) :
    (WeilDivisor.degreeZeroSubgroup (closedPoints C) ⧸ (degreeZeroPrincipal (pC) hp).range) ≃+
      Sheaf.H.{0} (etaleUnits U) 1 :=
  (degreeZeroPunctureClasses o (pC) hp).trans (puncturedWeilClassEtalePicard f j o outside dimC dimU)

end DimensionGrowth.EtaleCompactSections
