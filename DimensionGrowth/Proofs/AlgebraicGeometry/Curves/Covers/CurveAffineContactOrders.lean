/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveAffineContactFamily
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveDoubleContactJets
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.CurveEtaleParameterDerivative
public import Mathlib.RingTheory.Polynomial.Ideal
public import Mathlib.RingTheory.Unramified.LocalRing
public import TauCeti.RingTheory.Derivation.Localization

/-! On an étale coordinate chart, the affine incidence scheme imposes
actual double zeros in the ordinary local rings of the curve. -/

@[expose] public noncomputable section
open Polynomial IsLocalRing
namespace DimensionGrowth.CurveInterpolation

attribute [local instance] RingHom.ker_isPrime

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra k[X] A]
  [IsScalarTower k k[X] A] [Algebra.Etale k[X] A]

/-- The translated coordinate generates the maximal ideal of the stalk
at any rational point on an étale chart of the line. -/
theorem translatedParameter_generates (x : A →ₐ[k] k) :
    let q := RingHom.ker x
    let c := x (algebraMap k[X] A X)
    maximalIdeal (Localization.AtPrime q) =
      Ideal.span {algebraMap k[X] (Localization.AtPrime q) (X - C c)} := by
  let q := RingHom.ker x
  let c := x (algebraMap k[X] A X)
  let p := RingHom.ker (evalRingHom c)
  have ev : x.toRingHom.comp (algebraMap k[X] A) = evalRingHom c := by
    apply Polynomial.ringHom_ext
    · intro a
      change x (algebraMap k[X] A (C a)) = eval c (C a)
      rw [eval_C]
      change x (algebraMap k[X] A (algebraMap k k[X] a)) = a
      rw [← IsScalarTower.algebraMap_apply,x.commutes]; rfl
    · simp [c]
  let : q.LiesOver p := ⟨(congrArg RingHom.ker ev).symm⟩
  let := Localization.AtPrime.algebraOfLiesOver p q
  have eq := (Algebra.IsUnramifiedAt.map_eq k[X] p q).symm
  change maximalIdeal (Localization.AtPrime q) = _
  rw [eq,show p = Ideal.span {X - C c} from ker_evalRingHom c,Ideal.map_span,Set.image_singleton]

omit [Algebra k[X] A] [IsScalarTower k k[X] A] [Algebra.Etale k[X] A] in
/-- A simple marked zero has multiplicity at least one at its DVR stalk. -/
theorem rationalPoint_simpleOrder (x : A →ₐ[k] k)
    [IsDomain (Localization.AtPrime (RingHom.ker x))]
    [IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker x))]
    (g : A) (value : x g = 0) :
    1 ≤ Ring.ord (Localization.AtPrime (RingHom.ker x)) (algebraMap A _ g) := by
  let S := Localization.AtPrime (RingHom.ker x)
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible S
  have h : algebraMap A S g ∈ maximalIdeal S :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S (RingHom.ker x) _).mpr value
  have dvd := Ideal.mem_span_singleton.mp (hπ.maximalIdeal_eq ▸ h)
  simpa only [Ring.ord_of_irreducible hπ] using Ring.ord_le_ord_of_dvd dvd

/-- At any marked point on the étale curve chart, the ordinary order of a
function with zero value and zero parameter derivative is at least two. -/
theorem etaleParameter_doubleOrder (x : A →ₐ[k] k)
    [IsDomain (Localization.AtPrime (RingHom.ker x))]
    [IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker x))]
    (g : A) (value : x g = 0) (slope : x (etaleParameterDerivative (k := k) g) = 0) :
    2 ≤ Ring.ord (Localization.AtPrime (RingHom.ker x))
      (algebraMap A (Localization.AtPrime (RingHom.ker x)) g) := by
  let q := RingHom.ker x
  let S := Localization.AtPrime q
  let c := x (algebraMap k[X] A X)
  let π := algebraMap k[X] S (X - C c)
  let D : Derivation k S S := ((Algebra.linearMap A S).compDer (etaleParameterDerivative (k := k) (A := A))).extendOfIsLocalization q.primeCompl
  have comp (a : A) : D (algebraMap A S a) = algebraMap A S (etaleParameterDerivative (k := k) a) :=
    Derivation.extendOfIsLocalization_algebraMap ..
  have uniform : Irreducible π := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    (translatedParameter_generates x)
  have one : D π = 1 := by
    rw [show π = algebraMap A S (algebraMap k[X] A (X - C c)) from IsScalarTower.algebraMap_apply ..,
      comp,etaleParameterDerivative_algebraMap]
    simp
  apply doubleOrder_of_zero_derivative D uniform (one ▸ isUnit_one)
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S q _).mpr value
  · rw [comp]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S q _).mpr slope

/-- All rational points of the actual affine incidence family impose
order at least two at every doubled marking. -/
theorem affineContactPoint_doubleOrder {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : A) (w : Option ι → A)
    (z : affineContactAlgebra (etaleParameterDerivative (k := k)) d w →ₐ[k] k) :
    let D := etaleParameterDerivative (k := k) (A := A)
    let ψ := z.comp (contactQuotientMap D d w)
    let x (i : Option ι) := ψ.comp (contactMarkedEval i)
    let g := d + ∑ j, ψ (MvPolynomial.X j) • w j
    ∀ i, let S := Localization.AtPrime (RingHom.ker (x (some i)))
         ∀ [IsDomain S] [IsDiscreteValuationRing S], 2 ≤ Ring.ord S (algebraMap A S g) := by
  let D := etaleParameterDerivative (k := k) (A := A)
  let ψ := z.comp (contactQuotientMap D d w)
  let x (i : Option ι) := ψ.comp (contactMarkedEval i)
  let g := d + ∑ j, ψ (MvPolynomial.X j) • w j
  have vanish := affineContactPoint_vanishing D d w z
  dsimp only
  intro i _ _
  exact etaleParameter_doubleOrder (x (some i)) g (vanish.1 (some i)) (vanish.2 i)

end DimensionGrowth.CurveInterpolation
