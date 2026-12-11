/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.RingTheory.Valuation.Approximation
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! Valuations at distinct DVR points of a separated integral scheme are
inequivalent. Weak approximation moves a divisor away from a finite set of
closed points, reducing generation of degree-zero classes to that open. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Limits WithZero
universe u
namespace DimensionGrowth.DivisorMoving

variable {X : Scheme.{u}} [IsIntegral X] [X.IsSeparated]
private abbrev valAt (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] :=
  (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x)).valuation X.functionField

private lemma coe_equivValuationSubring {A K : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] [IsDiscreteValuationRing A] (a : A) :
    (IsDiscreteValuationRing.equivValuationSubring (A := A) (K := K) a : K) = algebraMap A K a := by
  rfl

private lemma eq_of_stalk_valuations_isEquiv {x y : X}
    [IsDiscreteValuationRing (X.presheaf.stalk x)] [IsDiscreteValuationRing (X.presheaf.stalk y)]
    (h : (valAt x).IsEquiv (valAt y)) : x = y := by
  let ex := IsDiscreteValuationRing.equivValuationSubring (A := X.presheaf.stalk x) (K := X.functionField)
  let ey := IsDiscreteValuationRing.equivValuationSubring (A := X.presheaf.stalk y) (K := X.functionField)
  have hv := congrArg ValuationSubring.toSubring ((Valuation.isEquiv_iff_valuationSubring _ _).mp h)
  let e := ey.trans ((RingEquiv.subringCongr hv.symm).trans ex.symm)
  have he (a : X.presheaf.stalk y) : algebraMap (X.presheaf.stalk x) X.functionField (e a) =
      algebraMap (X.presheaf.stalk y) X.functionField a := by
    rw [← coe_equivValuationSubring, ← coe_equivValuationSubring]
    change ((ex (e a)) : X.functionField) = (ey a : X.functionField)
    simp only [e, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
    rfl
  let i := Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField))
  have : IsSchemeTheoreticallyDominant i :=
    (isSchemeTheoreticallyDominant_SpecMap_iff _).mpr (IsFractionRing.injective ..)
  have gen (z : X) : Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk z) X.functionField)) ≫
      X.fromSpecStalk z = X.fromSpecStalk (genericPoint X) :=
    X.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes trivial)
  have comm : CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField) =
      CommRingCat.ofHom (algebraMap (X.presheaf.stalk y) X.functionField) := by ext a; exact he a
  -- Both arrows agree at the generic point; separatedness extends the equality.
  have eq : X.fromSpecStalk x = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.fromSpecStalk y := by
    apply TauCeti.ext_of_isSchemeTheoreticallyDominant i (terminal.from X) (Subsingleton.elim _ _)
    rw [← Category.assoc, ← Spec.map_comp, comm, gen]
    exact (gen y).symm
  have : IsLocalHom e.toRingHom := isLocalHom_of_leftInverse e.symm.toRingHom e.left_inv
  have pt := congrArg (fun f : Spec (X.presheaf.stalk x) ⟶ X ↦ f (IsLocalRing.closedPoint _)) eq
  change X.fromSpecStalk x (IsLocalRing.closedPoint _) = X.fromSpecStalk y (Spec.map (CommRingCat.ofHom e.toRingHom) (IsLocalRing.closedPoint _)) at pt
  have pt' : Spec.map (CommRingCat.ofHom e.toRingHom) (IsLocalRing.closedPoint _) = IsLocalRing.closedPoint (X.presheaf.stalk y) := IsLocalRing.comap_closedPoint e.toRingHom
  exact X.fromSpecStalk_closedPoint.symm.trans (pt.trans ((congrArg (X.fromSpecStalk y) pt').trans X.fromSpecStalk_closedPoint))

/-- Prescribe the order of one rational function at finitely many distinct
points with DVR local rings on a separated integral scheme. -/
theorem exists_unit_with_prescribed_orders [IsLocallyNoetherian X] {ι : Type*} [Finite ι]
    (p : ι → X) (hp : Function.Injective p) [∀ i, IsDiscreteValuationRing (X.presheaf.stalk (p i))]
    (r : ι → ℤ) : ∃ g : X.functionFieldˣ, ∀ i, X.ord (g : X.functionField) (p i) = r i := by
  classical
  rcases isEmpty_or_nonempty ι with h | ⟨i₀⟩
  · exact ⟨1, fun i ↦ isEmptyElim i⟩
  obtain ⟨g, hg⟩ := Valuation.exists_forall_sub_eq_exp (fun i ↦ valAt (p i))
    (fun i ↦ (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk (p i))).valuation_surjective X.functionField)
    (fun i j hij he ↦ hij (hp (eq_of_stalk_valuations_isEquiv he))) (fun _ ↦ 0) r
  simp only [sub_zero] at hg
  have nz : g ≠ 0 := by
    intro hzero
    have hi := hg (Classical.choice i₀)
    rw [hzero, map_zero] at hi
    exact WithZero.exp_ne_zero hi.symm
  refine ⟨Units.mk0 g nz,fun i ↦ ?_⟩
  change X.ord g (p i) = r i
  rw [X.ord_eq_iff Scheme.coheight_eq_one_of_isDiscreteValuationRing nz]
  simp only [Scheme.ordHom, Ring.ordFrac_eq_valuation_inv]
  rw [show (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk (p i))).valuation X.functionField g =
    WithZero.exp (-(r i)) from hg i, WithZero.exp_neg, inv_inv, WithZero.exp_eq_coe_ofAdd]

open TopologicalSpace
open TauCeti.AlgebraicGeometry (WeilDivisor)

variable [IsLocallyNoetherian X]
variable (princ : Additive X.functionFieldˣ →+ WeilDivisor (closedPoints X))
  (orders : ∀ a x, (princ a).coeff x = X.ord a.toMul.val x.val)

include orders

/-- Move a Weil divisor off a finite set of closed DVR points by a single
principal divisor; there is no restriction on the other orders. -/
theorem exists_principal_move (D : WeilDivisor (closedPoints X)) (s : Finset (closedPoints X))
    [∀ i : s, IsDiscreteValuationRing (X.presheaf.stalk i.val.val)] :
    ∃ a : Additive X.functionFieldˣ, Disjoint (D + princ a).support s := by
  classical
  let p : s → X := fun i ↦ i.val.val
  have hp : Function.Injective p := Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨g,hg⟩ := exists_unit_with_prescribed_orders p hp (fun i ↦ -D.coeff i.val)
  refine ⟨Additive.ofMul g, Finset.disjoint_left.mpr ?_⟩
  intro x hx hs
  apply WeilDivisor.mem_support_iff.mp hx
  rw [WeilDivisor.coeff_add, orders]
  exact add_eq_zero_iff_eq_neg.mpr (by simpa using (congrArg Neg.neg (hg ⟨x,hs⟩)).symm)

/-- To generate all degree-zero classes by a subgroup, it suffices to test
the point differences outside finitely many closed DVR points. The class map
kills principal divisors and the unweighted degree is zero on them. -/
theorem degreeZero_mem_of_cofinite_pointDifferences {A : Type*} [AddCommGroup A]
    (cls : WeilDivisor (closedPoints X) →+ A) (S : AddSubgroup A)
    (principal_zero : ∀ a, cls (princ a) = 0)
    (principal_degree : ∀ a, WeilDivisor.degree (princ a) = 0)
    (o : closedPoints X) (s : Finset (closedPoints X))
    [∀ i : s, IsDiscreteValuationRing (X.presheaf.stalk i.val.val)]
    (pairs : ∀ x ∉ s, cls (WeilDivisor.pointDifference x o) ∈ S)
    (D : WeilDivisor (closedPoints X)) (degree_zero : WeilDivisor.degree D = 0) : cls D ∈ S := by
  classical
  obtain ⟨a, h⟩ := exists_principal_move princ orders D s
  let E := D + princ a
  have degE : WeilDivisor.degree E = 0 := by simp [E,degree_zero,principal_degree]
  let corr := cls.comp (AddMonoidHom.id (WeilDivisor (closedPoints X)) -
    (zmultiplesHom _ (WeilDivisor.ofPoint o)).comp WeilDivisor.degree)
  have eq : corr E = ∑ x ∈ E.support, E x • corr (WeilDivisor.ofPoint x) := by
    calc
      _ = corr (E.sum fun x n ↦ Finsupp.single x n) := congrArg corr (Finsupp.sum_single E).symm
      _ = _ := by simp only [Finsupp.sum,map_sum,WeilDivisor.single_eq_zsmul_ofPoint,map_zsmul]
  have mem : corr E ∈ S := by
    rw [eq]
    apply S.sum_mem
    intro x hx
    apply S.zsmul_mem
    simpa [corr,WeilDivisor.pointDifference] using
      pairs x (fun hs ↦ Finset.disjoint_left.mp h hx hs)
  simpa [corr,degE,E,degree_zero,principal_zero,principal_degree] using mem

end DimensionGrowth.DivisorMoving
