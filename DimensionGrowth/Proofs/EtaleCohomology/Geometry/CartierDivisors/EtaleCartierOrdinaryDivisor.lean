/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierOpenEquations
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierPrincipalStalk
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperCurveProductFormula

/-! The closed-point coefficients of the principal étale Cartier divisor on a
smooth integral geometric curve are the ordinary normalized local orders. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X U : Scheme.{0}} [IsIntegral X] [IsIntegral U] {Ω : Type} [Field Ω] [IsSepClosed Ω]
local notation "Ab" => AddCommGrpCat.{0}
private theorem chart_principal (j : U ⟶ X) [IsOpenImmersion j] [IsAffine U]
    (q : Spec (.of Ω) ⟶ U) (s : Spec (.of Ω) ⟶ X) (fac : q ≫ j = s)
    [IsDiscreteValuationRing (X.presheaf.stalk (s default))]
    [IsDomain (etaleCartierRingGerm q)] [IsDiscreteValuationRing (etaleCartierRingGerm q)]
    (nq : q default ≠ genericPoint U) (a : Additive X.functionFieldˣ) :
    etaleCartierOpenStalkOrder j q nq
      ((eqToIso (congrArg (fun t : Spec (.of Ω) ⟶ X ↦ ((Scheme.pointSmallEtale t).sheafFiber
        (A := Ab)).obj (etaleCartierSequence X).X₃) fac.symm)).hom (principalEtaleCartierGerm s a)) =
      cartierLocalOrder (X.presheaf.stalk (s default)) X.functionField a := by
  subst s
  let t := q default
  have : IsDiscreteValuationRing (X.presheaf.stalk (j t)) :=
    inferInstanceAs (IsDiscreteValuationRing (X.presheaf.stalk ((q ≫ j) default)))
  have : IsDiscreteValuationRing (U.presheaf.stalk t) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (asIso (j.stalkMap t)).commRingCatIsoToRingEquiv
  let v := (Units.map j.functionFieldMap.hom.toMonoidHom).toAdditive a
  change etaleCartierAffineNonGenericStalkOrder q nq
    ((etaleCartier_openStalkIso j q).hom (principalEtaleCartierGerm (q ≫ j) a)) = _
  exact (congrArg (etaleCartierAffineNonGenericStalkOrder q nq) (etaleCartier_openStalkIso_principal j q a)).trans
    ((etaleCartierAffineNonGenericStalkOrder_principal q nq v).trans (cartierLocalOrder_open j t a))

/-- At every ordinary DVR of an integral scheme, the normalized geometric
Cartier order of a rational equation equals its ordinary order of vanishing. -/
theorem etaleCartierZariskiDVRStalkOrder_principal (s : Spec (.of Ω) ⟶ X)
    [IsDiscreteValuationRing (X.presheaf.stalk (s default))] (ng : s default ≠ genericPoint X)
    (a : Additive X.functionFieldˣ) :
    etaleCartierZariskiDVRStalkOrder s ng (principalEtaleCartierGerm s a) =
      cartierLocalOrder (X.presheaf.stalk (s default)) X.functionField a := by
  let V := X.affineCover.X (X.affineCover.idx (s default))
  let i : V ⟶ X := X.affineCover.f (X.affineCover.idx (s default))
  have hi : s default ∈ Set.range i := X.affineCover.covers (s default)
  let q := liftPointToOpen i s hi
  have fac : q ≫ i = s := liftPointToOpen_fac i s hi
  let t := q default
  have : Nonempty V := ⟨t⟩
  have : IsIntegral V := isIntegral_of_isOpenImmersion i
  have ft : i t = s default := congrArg (fun h : Spec (.of Ω) ⟶ X ↦ h default) fac
  have : IsDiscreteValuationRing (X.presheaf.stalk (i t)) := ft ▸ ‹IsDiscreteValuationRing (X.presheaf.stalk (s default))›
  have : IsDiscreteValuationRing (V.presheaf.stalk t) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (asIso (i.stalkMap t)).commRingCatIsoToRingEquiv
  obtain ⟨dom,dvr⟩ := etaleCartier_geometricDVR q
  have nq : t ≠ genericPoint V := fun h ↦ ng (ft.symm.trans ((congrArg i h).trans (genericPoint_eq_of_isOpenImmersion i)))
  exact chart_principal i q s fac nq a

section Smooth
variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [CompactSpace C]
  (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f] (dim : topologicalKrullDim C = 1)

/-- In the global Cartier-to-Weil comparison the coefficient of div(a) is
the order in the Zariski DVR at the original closed point. -/
theorem smoothCurveCartierWeilEquiv_principal [SmoothOfRelativeDimension 1 f]
    (a : Additive C.functionFieldˣ) (x : closedPoints C) :
    letI := smoothCartier_closedPointDVR f x.val x.property
    smoothCurveCartierWeilEquiv f dim (principalEtaleCartierDivisor C a) x =
      cartierLocalOrder (C.presheaf.stalk x.val) C.functionField a := by
  let p := curveClosedPoint f x
  have hp : p default = x.val := pointOfClosedPoint_apply ..
  have closed : IsClosed {p default} := hp ▸ x.property
  have := smoothCartier_closedPointDVR f (p default) closed
  have ng : p default ≠ genericPoint C := hp ▸ closedPoint_ne_curveGeneric x dim
  unfold smoothCurveCartierWeilEquiv
  rw [geometricCartierWeilDivisors_principal]
  change etaleCartierZariskiDVRStalkOrder p ng (principalEtaleCartierGerm p a) = _
  rw [etaleCartierZariskiDVRStalkOrder_principal]
  generalize p default = t at *
  subst t
  rfl

end Smooth

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f] [SmoothOfRelativeDimension 1 f] (dim : topologicalKrullDim C = 1)
open TauCeti.AlgebraicGeometry (WeilDivisor)

/-- A principal étale Cartier divisor is the ordinary finite divisor of the
same rational function, including its signs and all its multiplicities. -/
theorem smoothCurveCartierWeilEquiv_principalDivisor (a : Additive C.functionFieldˣ) :
    smoothCurveCartierWeilEquiv f dim (principalEtaleCartierDivisor C a) =
      ordinaryClosedPrincipalDivisor C dim a := by
  apply WeilDivisor.ext
  intro x
  let y := curveClosedEquivCodimensionOne dim x
  have := smoothCartier_closedPointDVR f x.val x.property
  have : IsDiscreteValuationRing (C.presheaf.stalk y.val) := smoothCartier_closedPointDVR f x.val x.property
  have hx := ordinaryCurveOrder_eq_cartierLocalOrder C y a
  rw [WeilDivisor.OrderSystem.coeff_principalDivisor] at hx
  exact (smoothCurveCartierWeilEquiv_principal f dim a x).trans
    (hx.symm.trans (ordinaryClosedPrincipalDivisor_coeff C dim a x).symm)

/-- Divisor classes on the full small étale site in the ordinary closed-point
presentation. The isomorphism uses the actual principal divisor homomorphism. -/
def smoothCurveWeilClassEtalePicard :
    (WeilDivisor (closedPoints C) ⧸ (ordinaryClosedPrincipalDivisor C dim).range) ≃+
      Sheaf.H.{0} (etaleUnits C) 1 := by
  let e := smoothCurveCartierWeilEquiv f dim
  have principal : (principalEtaleCartierDivisor C).range.map e.toAddMonoidHom =
      (ordinaryClosedPrincipalDivisor C dim).range := by
    ext z
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, (smoothCurveCartierWeilEquiv_principalDivisor f dim a).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, smoothCurveCartierWeilEquiv_principalDivisor f dim a⟩
  exact (QuotientAddGroup.congr _ _ e principal).symm.trans (etaleCartierPicardEquiv C)

theorem smoothCurveWeilClassEtalePicard_divisor (d : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0) :
    smoothCurveWeilClassEtalePicard f dim (QuotientAddGroup.mk (smoothCurveCartierWeilEquiv f dim d)) =
      Sheaf.H.δ (etaleCartierSequence_shortExact C) 0 1 rfl d := by
  change etaleCartierPicardEquiv C (QuotientAddGroup.mk
    ((smoothCurveCartierWeilEquiv f dim).symm (smoothCurveCartierWeilEquiv f dim d))) = _
  rw [AddEquiv.symm_apply_apply, etaleCartierPicardEquiv_mk]

end DimensionGrowth.EtaleCompactSections
