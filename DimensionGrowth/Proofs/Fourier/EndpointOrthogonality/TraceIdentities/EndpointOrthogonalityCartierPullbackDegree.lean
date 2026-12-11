/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurveCartierDeck
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierOrdinaryDivisor

/-! A scheme automorphism of a smooth geometric curve permutes the actual étale
Cartier orders. No compatibility with the ground-field structure map is required. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsIntegral X]
   [IsNoetherian X] (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
   [SmoothOfRelativeDimension 1 f] (dim : topologicalKrullDim X = 1) (a : X ≅ X)
local notation "D" => (etaleCartierSequence X).X₃
local notation "ord" => smoothCurveCartierWeilEquiv f dim
local notation "pr" => principalEtaleCartierDivisor X
local notation "pull" => etaleCartierDeckPullback a
local notation "p" x:arg => curveClosedPoint f x

/-- The induced permutation of ordinary closed points. -/
def closedPointPermutation {Y : Scheme.{0}} (v : Y ≅ Y) : Equiv.Perm (closedPoints Y) where
  toFun x := ⟨v.hom x.val,mem_closedPoints_iff.mpr (by simpa only [Set.image_singleton,Scheme.Hom.homeomorph_apply] using v.hom.homeomorph.isClosedMap _ x.property)⟩
  invFun x := ⟨v.inv x.val,mem_closedPoints_iff.mpr (by simpa only [Set.image_singleton,Scheme.Hom.homeomorph_apply] using v.inv.homeomorph.isClosedMap _ x.property)⟩
  left_inv x := Subtype.ext (congrArg (fun t : Y ⟶ Y ↦ t x.val) v.hom_inv_id)
  right_inv x := Subtype.ext (congrArg (fun t : Y ⟶ Y ↦ t x.val) v.inv_hom_id)

private theorem order_zero (d : Sheaf.H.{0} (D) 0) (x : closedPoints X) :
    (ord d) x = 0 ↔ globalEtaleGerm (p x) (D) d = 0 := by
  unfold smoothCurveCartierWeilEquiv
  rw [geometricCartierWeilDivisors_apply]
  exact AddEquiv.map_eq_zero_iff _

private theorem pull_germ_zero (d : Sheaf.H.{0} (D) 0) (x : closedPoints X)
    (h : globalEtaleGerm (p ((closedPointPermutation a) x)) (D) d = 0) :
    globalEtaleGerm (p x) (D) ((pull) d) = 0 := by
  let y := (closedPointPermutation a) x
  have same : (p y) default = (p x ≫ a.hom) default :=
    (pointOfClosedPoint_apply f _ y.property default).trans
      (congrArg a.hom (pointOfClosedPoint_apply f _ x.property default).symm)
  let z := Sheaf.H.pullback (isoRestriction a AddCommGrpCat.{0})
    (isoRestrictionConstant a _ (AddCommGrpCat.of (ULift.{0} ℤ))) (D) 0 d
  change globalEtaleGerm (p x) (D) (Sheaf.H.map (etaleCartier_openIso a.hom).hom 0 z) = 0
  rw [globalEtaleGerm_natural]
  have zero := (isoRestriction_germ_zero_iff a (p x) (D) d).mpr
    (globalEtaleGerm_zero_of_same_point (p y) _ same (D) d h)
  exact (congrArg ((Scheme.pointSmallEtale (p x)).sheafFiber.map (etaleCartier_openIso a.hom).hom) zero).trans (map_zero _)

/-- Coefficient by coefficient, pullback of an étale Cartier divisor has the ordinary
Weil multiplicity at the image point. -/
theorem smoothCartierDeck_order (d : Sheaf.H.{0} (D) 0) (x : closedPoints X) :
    (ord ((pull) d)) x = (ord d) ((closedPointPermutation a) x) := by
  let y := (closedPointPermutation a) x
  have := smoothCartier_closedPointDVR f y.val y.property
  obtain ⟨u,hu⟩ := cartierLocalOrder_surjective (X.presheaf.stalk y.val) X.functionField ((ord d) y)
  have value : (ord (pr u)) y = (ord d) y := (smoothCurveCartierWeilEquiv_principal f dim u y).trans hu
  have hz : (ord (d-pr u)) y = 0 := by
    rw [map_sub,Finsupp.sub_apply]
    exact sub_eq_zero.mpr value.symm
  have h₀ := (order_zero f dim _ x).mpr (pull_germ_zero f a _ x ((order_zero f dim _ y).mp hz))
  rw [map_sub,map_sub] at h₀
  have eq := sub_eq_zero.mp h₀
  have rational := etaleCartierDeckPullback_principal a u
  rw [rational] at eq
  have := smoothCartier_closedPointDVR f x.val x.property
  have : IsDiscreteValuationRing (X.presheaf.stalk (a.hom x.val)) :=
    smoothCartier_closedPointDVR f y.val y.property
  exact eq.trans ((smoothCurveCartierWeilEquiv_principal f dim _ x).trans
    ((cartierLocalOrder_open a.hom x.val u).trans hu))

/-- Unweighted geometric degree is fixed by every scheme automorphism. -/
theorem smoothCartierDeck_degree (d : Sheaf.H.{0} (D) 0) :
    WeilDivisor.degree (ord ((pull) d)) = WeilDivisor.degree (ord d) := by
  let e := closedPointPermutation a
  have eq : ord ((pull) d) = WeilDivisor.pullback e.injective (ord d) := by
    apply WeilDivisor.ext
    intro x
    exact smoothCartierDeck_order f dim a d x
  rw [eq]
  have deg (v : WeilDivisor (closedPoints X)) :
      WeilDivisor.degree (WeilDivisor.pullback e.injective v) = WeilDivisor.degree v := by
    refine WeilDivisor.induction_add_ofPoint (P := fun w ↦
      WeilDivisor.degree (WeilDivisor.pullback e.injective w) = WeilDivisor.degree w) (by simp) ?_ v
    intro t y
    obtain ⟨x,rfl⟩ := e.surjective y
    simp only [map_add,WeilDivisor.pullback_ofPoint,WeilDivisor.degree_ofPoint,add_left_inj]
  exact deg _

end DimensionGrowth.EndpointOrthogonality
