/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.CurveBoundedContactDirections
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.CurveEtaleContactDivisorOrders

/-! Global bounded interpolation and the moving étale chart agree on the
same sections. The numerators of all resulting sections lie in the
original affine ring before passing to the étale chart. -/

@[expose] public noncomputable section
open AlgebraicGeometry Polynomial
namespace DimensionGrowth.CurveInterpolation

attribute [local instance] RingHom.ker_isPrime

/-- From bounded interpolation in the original ring, obtain a nonempty
open of the actual chart. Every simple mark in that open admits a single
global numerator, nonzero and regular after division at all prescribed
infinite places, vanishing at every auxiliary mark and with the required
simple/double orders at pairwise distinct primes. Each moving evaluation
sees a nonzero direction, while all directions vanish at each auxiliary
evaluation. Thus a moving mark cannot collide with a fixed zero. -/
theorem exists_open_bounded_contact_family_away
    {k A R F Γ ν ι κ : Type} [Field k] [IsAlgClosed k] [NeZero (2 : k)]
    [CommRing R] [Algebra k R] [CommRing A] [IsDedekindDomain A] [Algebra k A]
    [Algebra k[X] A] [IsScalarTower k k[X] A] [Algebra.Etale k[X] A]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero Γ]
    (r : R →ₐ[k] A) (e : R →ₐ[k] F) (v : ν → Valuation F Γ) [∀ j, (v j).IsTrivialOn k]
    (a b : R) (x : A →ₐ[k] k) (y : ι → A →ₐ[k] k) (aux : κ → R →ₐ[k] k)
    (simple : x (r a) = 0) (double : ∀ i, y i (r b) = 0) (away : ∀ i, y i (r a) ≠ 0)
    (transverse : ∀ i, y i (etaleParameterDerivative (k := k) (r b)) ≠ 0)
    (fixed : ∀ i, aux i (a * b ^ 2) = 0)
    (interp : let z : Option ι ⊕ κ → R →ₐ[k] k :=
        Sum.elim (fun i ↦ (Option.elim' x y i).comp r) aux
      ∀ values : Option ι ⊕ κ → k, ∃ t : R, (∀ i, z i t = values i) ∧
        ∀ j, v j (e t / e (a * b ^ 2)) ≤ 1) :
    ∃ V : (Spec (.of A)).Opens, Spec.map (CommRingCat.ofHom x.toRingHom) (IsLocalRing.closedPoint k) ∈ V ∧
      ∀ x' : A →ₐ[k] k, Spec.map (CommRingCat.ofHom x'.toRingHom) (IsLocalRing.closedPoint k) ∈ V →
        ∃ (y' : ι → A →ₐ[k] k) (g : R),
          let q (i : Option ι) := RingHom.ker (Option.elim' x' y' i)
          (∀ i j, (Option.elim' x' y' i).comp r ≠ aux j) ∧ Function.Injective q ∧ g ≠ 0 ∧ (∀ i, aux i g = 0) ∧
          (∀ j, v j (e g / e (a * b ^ 2)) ≤ 1) ∧
          1 ≤ Ring.ord (Localization.AtPrime (q none)) (algebraMap A _ (r g)) ∧
          ∀ i, 2 ≤ Ring.ord (Localization.AtPrime (q (some i))) (algebraMap A _ (r g)) := by
  let z : Option ι ⊕ κ → R →ₐ[k] k := Sum.elim (fun i ↦ (Option.elim' x y i).comp r) aux
  obtain ⟨w,matrix,zeros,bounds⟩ := exists_bounded_contactDirections z e (e (a * b ^ 2)) v interp
  have independent : (Matrix.of fun l i : Option ι ↦ i.elim (x (r (w l))) (fun j ↦ y j (r (w l)))).det ≠ 0 := by
    have ev (l i : Option ι) : i.elim (x (r (w l))) (fun j ↦ y j (r (w l))) = z (Sum.inl i) (w l) := by
      cases i <;> rfl
    simp only [ev,matrix]
    exact one_ne_zero
  obtain ⟨V,hx,hV⟩ := exists_open_parameterContact_orders_nonzeroDirections (r a) (r b) (fun j ↦ r (w j)) x y
    simple double away transverse independent
  refine ⟨V,hx,fun x' hx' ↦ ?_⟩
  obtain ⟨y',c,directions,distinct,nonzero,first,rest⟩ := hV x' hx'
  let g := a * b ^ 2 + ∑ j, c j • w j
  have image : r g = r a * r b ^ 2 + ∑ j, c j • r (w j) := by simp [g]
  refine ⟨y',g,?_,distinct,?_,?_,?_,image ▸ first,fun i ↦ image ▸ rest i⟩
  · intro i j collision
    obtain ⟨l,nonzeroEval⟩ := directions i
    exact nonzeroEval ((DFunLike.congr_fun collision (w l)).trans (zeros l j))
  · intro h
    exact nonzero (image.symm.trans (h ▸ map_zero r))
  · intro i
    have zw (l : Option ι) : aux i (w l) = 0 := zeros l i
    simp [g,fixed i,zw]
  · apply contactSection_bounded e v _ w _ _ bounds c
    intro j
    by_cases h : e (a * b ^ 2) = 0
    · rw [h,zero_div,map_zero]
      exact zero_le_one
    · rw [div_self h,map_one]

/-- A bounded nonzero numerator has the prescribed simple and double orders. -/
theorem exists_open_bounded_contact_family
    {k A R F Γ ν ι κ : Type} [Field k] [IsAlgClosed k] [NeZero (2 : k)]
    [CommRing R] [Algebra k R] [CommRing A] [IsDedekindDomain A] [Algebra k A]
    [Algebra k[X] A] [IsScalarTower k k[X] A] [Algebra.Etale k[X] A]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero Γ]
    (r : R →ₐ[k] A) (e : R →ₐ[k] F) (v : ν → Valuation F Γ) [∀ j, (v j).IsTrivialOn k]
    (a b : R) (x : A →ₐ[k] k) (y : ι → A →ₐ[k] k) (aux : κ → R →ₐ[k] k)
    (simple : x (r a) = 0) (double : ∀ i, y i (r b) = 0) (away : ∀ i, y i (r a) ≠ 0)
    (transverse : ∀ i, y i (etaleParameterDerivative (k := k) (r b)) ≠ 0)
    (fixed : ∀ i, aux i (a * b ^ 2) = 0)
    (interp : let z : Option ι ⊕ κ → R →ₐ[k] k :=
        Sum.elim (fun i ↦ (Option.elim' x y i).comp r) aux
      ∀ values : Option ι ⊕ κ → k, ∃ t : R, (∀ i, z i t = values i) ∧
        ∀ j, v j (e t / e (a * b ^ 2)) ≤ 1) :
    ∃ V : (Spec (.of A)).Opens, Spec.map (CommRingCat.ofHom x.toRingHom) (IsLocalRing.closedPoint k) ∈ V ∧
      ∀ x' : A →ₐ[k] k, Spec.map (CommRingCat.ofHom x'.toRingHom) (IsLocalRing.closedPoint k) ∈ V →
        ∃ (y' : ι → A →ₐ[k] k) (g : R),
          let q (i : Option ι) := RingHom.ker (Option.elim' x' y' i)
          Function.Injective q ∧ g ≠ 0 ∧ (∀ i, aux i g = 0) ∧
          (∀ j, v j (e g / e (a * b ^ 2)) ≤ 1) ∧
          1 ≤ Ring.ord (Localization.AtPrime (q none)) (algebraMap A _ (r g)) ∧
          ∀ i, 2 ≤ Ring.ord (Localization.AtPrime (q (some i))) (algebraMap A _ (r g)) := by
  obtain ⟨V,hx,hV⟩ := exists_open_bounded_contact_family_away r e v a b x y aux simple double away transverse fixed interp
  refine ⟨V,hx,fun x' hx' ↦ ?_⟩
  obtain ⟨y',g,_,values⟩ := hV x' hx'
  exact ⟨y',g,values⟩

end DimensionGrowth.CurveInterpolation
