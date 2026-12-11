/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioRankShear
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphCoordinateRing
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageGrid
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.Algebra.MvPolynomial.Funext

/-! Polynomial coordinates on two reduced affine closures, allowing
polynomial inverses defined only on the supports. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.CubicRatio
open FourierConstructibleCurve
variable {F : Type} [Field F] {m n : ℕ}

theorem eval_coordinate_substitution (c : Fin m → Poly F n) (p : Poly F m) (y : Vec F n) :
    eval y (aeval c p)=eval (topTwistChartMap c y) p := by
  change aeval (R:=F) y (aeval c p)=_
  rw [comp_aeval_apply,aeval_eq_eval]
  rfl

def pullClosure (S : Set (Vec F m)) (T : Set (Vec F n)) (c : Fin m → Poly F n)
    (maps : ∀ y ∈ T, topTwistChartMap c y∈S) : fourierComponentRing S →ₐ[F] fourierComponentRing T :=
  Ideal.Quotient.liftₐ (vanishingIdeal F S) ((Ideal.Quotient.mkₐ F (vanishingIdeal F T)).comp (aeval c)) fun p hp ↦ by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro y hy
    change eval y (aeval c p)=0
    exact (eval_coordinate_substitution c p y).trans (hp _ (maps y hy))

def supportClosureIso (S : Set (Vec F m)) (T : Set (Vec F n)) (c : Fin m → Poly F n) (d : Fin n → Poly F m)
    (ct : ∀ y ∈ T,topTwistChartMap c y∈S) (ds : ∀ x ∈ S,topTwistChartMap d x∈T)
    (left : ∀ x∈S,topTwistChartMap c (topTwistChartMap d x)=x)
    (right : ∀ y∈T,topTwistChartMap d (topTwistChartMap c y)=y) :
    fourierComponentRing S ≃ₐ[F] fourierComponentRing T := by
  apply AlgEquiv.ofAlgHom (pullClosure S T c ct) (pullClosure T S d ds)
  · apply AlgHom.ext
    intro a
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    apply Ideal.Quotient.eq.mpr
    intro y hy
    change eval y (aeval c (aeval d p)-p)=0
    rw [map_sub,eval_coordinate_substitution,eval_coordinate_substitution,right y hy,sub_self]
  · apply AlgHom.ext
    intro a
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    apply Ideal.Quotient.eq.mpr
    intro x hx
    change eval x (aeval d (aeval c p)-p)=0
    rw [map_sub,eval_coordinate_substitution,eval_coordinate_substitution,left x hx,sub_self]

/-- On any single chart the product of its inequations cuts out the
support on the reduced closure. Here there is one such inequation. -/
theorem principalChart {S : Set (Vec F m)} (D : Poly F m) (R : List (Poly F m))
    (mem : ∀ x, x∈S ↔ eval x D≠0 ∧ ∀ p∈R,eval x p=0)
    (x : zeroLocus F (vanishingIdeal F S)) : x.val∈S ↔ eval x.val D≠0 := by
  refine ⟨fun hx ↦ ((mem _).mp hx).1,fun h ↦ (mem _).mpr ⟨h,?_⟩⟩
  intro p hp
  exact x.property p (fun y hy ↦ ((mem y).mp hy).2 p hp)

theorem chartConstructible {S : Set (Vec F m)} (D : Poly F m) (R : List (Poly F m))
    (mem : ∀ x, x∈S ↔ eval x D≠0 ∧ ∀ p∈R,eval x p=0) :
    ∃ b,complexity S b := by
  let U : Chart F m := ⟨R,[D]⟩
  obtain ⟨b,cap⟩ := U.exists_bound
  have eq : S=U.carrier := by ext x;rw [mem]; simp [U,Chart.carrier,and_comm]
  exact ⟨_,eq ▸ Chart.complexity_carrier cap⟩

end DimensionGrowth.CubicRatio
