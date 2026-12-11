/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierWeilDegree
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierSmoothCurveOrder
public import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed

/-! On a normal geometric curve the actual étale Cartier divisor group is
the group of finite integer cycles on the closed points. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [CompactSpace C]
  (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f] (dim : topologicalKrullDim C = 1)

omit [CompactSpace C] in
/-- A closed point with integrally closed local ring has a DVR as its
ordinary local ring, and the étale Cartier stalk has its normalized order. -/
def normalCurveClosedOrder (x : closedPoints C) [IsIntegrallyClosed (C.presheaf.stalk x.val)] :
    closedCartierStalk f x ≃+ ℤ := by
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian f
  have nongeneric := closedPoint_ne_curveGeneric x dim
  have ht : Order.coheight x.val = 1 := by
    apply le_antisymm
    · exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim x.val).trans_eq dim
    · rw [Order.one_le_iff_pos,Order.coheight_pos]
      intro max
      exact nongeneric (Specializes.antisymm (max (genericPoint_specializes x.val))
        (genericPoint_specializes x.val)).eq
  have : IsDiscreteValuationRing (C.presheaf.stalk x.val) := by
    apply IsDiscreteValuationRing.of_ringKrullDim_eq_one
    rw [ringKrullDim_stalk_eq_coheight,ht]
    rfl
  let p := curveClosedPoint f x
  have hp : p default = x.val := pointOfClosedPoint_apply ..
  have : IsDiscreteValuationRing (C.presheaf.stalk (p default)) := hp ▸ ‹IsDiscreteValuationRing (C.presheaf.stalk x.val)›
  exact etaleCartierZariskiDVRStalkOrder p (hp ▸ nongeneric)

variable [∀ x : closedPoints C, IsIntegrallyClosed (C.presheaf.stalk x.val)]

/-- Global Cartier divisors on the full small étale site of a normal
geometric integral curve, in finite Weil divisor coordinates. -/
def normalCurveCartierWeilEquiv :
    Sheaf.H.{0} (etaleCartierSequence C).X₃ 0 ≃+ WeilDivisor (closedPoints C) :=
  geometricCartierWeilDivisors f dim (fun x ↦ normalCurveClosedOrder f dim x)

/-- Every integer is the degree of a global étale Cartier divisor on such a curve. -/
theorem normalCurveCartierDegree_surjective :
    Function.Surjective (WeilDivisor.degree.comp (normalCurveCartierWeilEquiv f dim).toAddMonoidHom) :=
  geometricCartierDegree_surjective f dim (fun x ↦ normalCurveClosedOrder f dim x)

omit [∀ x : closedPoints C, IsIntegrallyClosed (C.presheaf.stalk x.val)] in
/-- On a smooth integral curve the local orders are supplied by étale
coordinates over the affine line. -/
def smoothCurveCartierWeilEquiv [SmoothOfRelativeDimension 1 f] :
    Sheaf.H.{0} (etaleCartierSequence C).X₃ 0 ≃+ WeilDivisor (closedPoints C) :=
  geometricCartierWeilDivisors f dim fun x ↦ etaleCartierSmoothCurveStalkOrder f (curveClosedPoint f x)
    (by
      have hp : curveClosedPoint f x (default : Spec (.of k)) = x.val := pointOfClosedPoint_apply ..
      rw [hp]
      exact x.property)

omit [∀ x : closedPoints C, IsIntegrallyClosed (C.presheaf.stalk x.val)] in
/-- The geometric degree built from all closed-point Cartier orders is onto. -/
theorem smoothCurveCartierDegree_surjective [SmoothOfRelativeDimension 1 f] :
    Function.Surjective (WeilDivisor.degree.comp (smoothCurveCartierWeilEquiv f dim).toAddMonoidHom) := by
  obtain ⟨x,_,hx⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := C))
  let : Nonempty (closedPoints C) := ⟨⟨x,hx⟩⟩
  exact WeilDivisor.degree_surjective.comp (smoothCurveCartierWeilEquiv f dim).surjective

end DimensionGrowth.EtaleCompactSections
