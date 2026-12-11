/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.CurveEtaleContactIncidence
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveAffineContactOrders
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Smooth.Flat

/-! Nondegenerate contact on a Dedekind étale parameter chart gives
distinct closed primes and nonzero functions with prescribed lower
bounds in their actual valuation rings. -/

@[expose] public noncomputable section
open AlgebraicGeometry Polynomial
namespace DimensionGrowth.CurveInterpolation

attribute [local instance] RingHom.ker_isPrime

variable {k A : Type} [Field k] [CommRing A] [IsDedekindDomain A] [Algebra k A]
  [Algebra k[X] A] [IsScalarTower k k[X] A] [Algebra.Etale k[X] A]

/-- A rational point on a nonzero integral étale chart over the line is
a nonzero prime of its affine Dedekind ring. -/
theorem etaleChartPointKer_ne_bot (x : A →ₐ[k] k) : RingHom.ker x ≠ ⊥ := by
  let c := x (algebraMap k[X] A X)
  let π := algebraMap k[X] A (X - C c)
  have ne : π ≠ 0 := (map_ne_zero_iff (algebraMap k[X] A)
    (FaithfulSMul.algebraMap_injective k[X] A)).mpr (X_sub_C_ne_zero c)
  have mem : π ∈ RingHom.ker x := by
    change x (algebraMap k[X] A (X - C c)) = 0
    rw [map_sub,map_sub]
    change x (algebraMap k[X] A X) - x (algebraMap k[X] A (algebraMap k k[X] c)) = 0
    rw [← IsScalarTower.algebraMap_apply,x.commutes]
    exact sub_self _
  intro bot
  exact ne (Ideal.mem_bot.mp (bot ▸ mem))

omit [IsDedekindDomain A] [Algebra k[X] A] [IsScalarTower k k[X] A] [Algebra.Etale k[X] A] in
/-- Two rational points define the same ideal exactly when their evaluations
agree. Subtracting a scalar tests a value in the kernel of the point. -/
theorem rationalPoint_kernel_injective : Function.Injective (fun x : A →ₐ[k] k ↦ RingHom.ker x) := by
  intro x y h
  ext a
  have mem : a - algebraMap k A (x a) ∈ RingHom.ker x := by simp [RingHom.mem_ker]
  change RingHom.ker x = RingHom.ker y at h
  rw [h] at mem
  change y (a - algebraMap k A (x a)) = 0 at mem
  exact (sub_eq_zero.mp (by simpa only [map_sub,AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply] using mem)).symm

/-- A neighborhood of the distinguished point admits genuinely distinct
marked primes and a nonzero common regular function. Its local orders in
their valuation rings are at least one and two, respectively. -/
theorem exists_open_parameterContact_orders_nonzeroDirections [IsAlgClosed k] [NeZero (2 : k)]
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a b : A) (w : Option ι → A) (x : A →ₐ[k] k) (y : ι → A →ₐ[k] k)
    (simple : x a = 0) (double : ∀ i, y i b = 0)
    (away : ∀ i, y i a ≠ 0) (transverse : ∀ i, y i (etaleParameterDerivative (k := k) b) ≠ 0)
    (independent : (Matrix.of fun l j : Option ι ↦ j.elim (x (w l)) (fun i ↦ y i (w l))).det ≠ 0) :
    ∃ V : (Spec (.of A)).Opens, Spec.map (CommRingCat.ofHom x.toRingHom) (IsLocalRing.closedPoint k) ∈ V ∧
      ∀ x' : A →ₐ[k] k, Spec.map (CommRingCat.ofHom x'.toRingHom) (IsLocalRing.closedPoint k) ∈ V →
        ∃ (y' : ι → A →ₐ[k] k) (c : Option ι → k),
          let g := a * b ^ 2 + ∑ j, c j • w j
          let q (i : Option ι) := RingHom.ker (Option.elim' x' y' i)
          (∀ i, ∃ l, Option.elim' x' y' i (w l) ≠ 0) ∧ Function.Injective q ∧ g ≠ 0 ∧
          1 ≤ Ring.ord (Localization.AtPrime (q none)) (algebraMap A _ g) ∧
          ∀ i, 2 ≤ Ring.ord (Localization.AtPrime (q (some i))) (algebraMap A _ g) := by
  obtain ⟨V,hx,hV⟩ := exists_open_parameterContact_nonzeroDirections a b w x y simple double away transverse independent
  refine ⟨V,hx,fun x' hx' ↦ ?_⟩
  obtain ⟨y',c,directions,inj,first,rest⟩ := hV x' hx'
  let g := a * b ^ 2 + ∑ j, c j • w j
  have dvr (z : A →ₐ[k] k) : IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker z)) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A (etaleChartPointKer_ne_bot z) _
  refine ⟨y',c,directions,rationalPoint_kernel_injective.comp inj,?_,rationalPoint_simpleOrder x' g first,?_⟩
  · intro h
    let i : ι := Classical.choice inferInstance
    apply (rest i).2.2
    rw [h,map_zero,map_zero,map_zero]
  · intro i
    exact etaleParameter_doubleOrder (y' i) g (rest i).1 (rest i).2.1

/-- All moving zeros satisfy their prescribed ordinary DVR orders. -/
theorem exists_open_parameterContact_orders [IsAlgClosed k] [NeZero (2 : k)]
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a b : A) (w : Option ι → A) (x : A →ₐ[k] k) (y : ι → A →ₐ[k] k)
    (simple : x a = 0) (double : ∀ i, y i b = 0)
    (away : ∀ i, y i a ≠ 0) (transverse : ∀ i, y i (etaleParameterDerivative (k := k) b) ≠ 0)
    (independent : (Matrix.of fun l j : Option ι ↦ j.elim (x (w l)) (fun i ↦ y i (w l))).det ≠ 0) :
    ∃ V : (Spec (.of A)).Opens, Spec.map (CommRingCat.ofHom x.toRingHom) (IsLocalRing.closedPoint k) ∈ V ∧
      ∀ x' : A →ₐ[k] k, Spec.map (CommRingCat.ofHom x'.toRingHom) (IsLocalRing.closedPoint k) ∈ V →
        ∃ (y' : ι → A →ₐ[k] k) (c : Option ι → k),
          let g := a * b ^ 2 + ∑ j, c j • w j
          let q (i : Option ι) := RingHom.ker (Option.elim' x' y' i)
          Function.Injective q ∧ g ≠ 0 ∧
          1 ≤ Ring.ord (Localization.AtPrime (q none)) (algebraMap A _ g) ∧
          ∀ i, 2 ≤ Ring.ord (Localization.AtPrime (q (some i))) (algebraMap A _ g) := by
  obtain ⟨V,hx,hV⟩ := exists_open_parameterContact_orders_nonzeroDirections a b w x y simple double away transverse independent
  refine ⟨V,hx,fun x' hx' ↦ ?_⟩
  obtain ⟨y',c,_,values⟩ := hV x' hx'
  exact ⟨y',c,values⟩

end DimensionGrowth.CurveInterpolation
