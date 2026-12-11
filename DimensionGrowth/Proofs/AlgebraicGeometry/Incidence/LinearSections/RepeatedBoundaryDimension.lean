/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.DivisorialCubicSections
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! A double linear factor on a hyperplane section forces a singular
locus of codimension at most two inside the hypersurface. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- The equations Y = W = Q = 0 force all first derivatives of
Y Q + W² L to vanish. Their intersection through the origin loses
at most three dimensions, including when a cut vanishes identically. -/
theorem repeatedBoundary_singularDimension {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
    (Y W Q L : Poly k n) (y : eval 0 Y = 0) (w : eval 0 W = 0) (q : eval 0 Q = 0) :
    (n : WithBot ℕ∞) ≤ affineDim (singularCone (Y*Q + W^2*L)) + 3 := by
  let M := vanishingIdeal k ({0} : Set (Vec k n))
  have vanish (f) : f ∈ [Y,W,Q] → f ∈ M := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl | rfl | rfl) <;> apply (mem_vanishingIdeal_singleton_iff _ _).mpr
    · exact y
    · exact w
    · exact q
  obtain ⟨P,prime,_,cuts,lower⟩ := successiveCuts_dimension M [Y,W,Q] vanish ⊥ Ideal.isPrime_bot bot_le
  have inside : zeroLocus k P ⊆ singularCone (Y*Q + W^2*L) := by
    intro x hx
    have ey : eval x Y = 0 := hx _ (cuts Y (by simp))
    have ew : eval x W = 0 := hx _ (cuts W (by simp))
    have eq : eval x Q = 0 := hx _ (cuts Q (by simp))
    exact ⟨by simp [ey,ew],fun i ↦ by simp [sq,ey,ew,eq]⟩
  have dP : affineDim (zeroLocus k P) = ringKrullDim (Poly k n ⧸ P) := by
    rw [affineDim,IsPrime.vanishingIdeal_zeroLocus]
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin,← dP] at lower
  exact lower.trans (by simpa using add_le_add_left (affineDim_mono inside) (3 : WithBot ℕ∞))

/-- The singular codimension is measured inside `F = 0`. Codimension three excludes the
displayed square-factor form over the algebraic closure. -/
theorem codimThree_excludes_repeatedBoundary {K : Type} [Field K] {n : ℕ} {F : Poly K n}
    (codim : singularCodim F 3) (Y W Q L : Poly (Alg K) n)
    (y : eval 0 Y = 0) (w : eval 0 W = 0) (q : eval 0 Q = 0) :
    geometric F ≠ Y*Q + W^2*L := by
  rintro identity
  obtain ⟨e,edim,hn⟩ := codim
  have le := repeatedBoundary_singularDimension Y W Q L y w q
  rw [← identity,edim] at le
  have bound : n ≤ e+3 := by exact_mod_cast le
  omega

/-- Pointwise form on the actual geometric hyperplane. Any double
linear factor of a cubic restriction would give W² L there. Its
homogeneous quadratic quotient after division by Y vanishes at zero. -/
theorem codimThree_noSquaredLinearFactor {K : Type} [Field K] {n : ℕ} {F : Poly K n}
    (cubic : F.IsHomogeneous 3) (codim : singularCodim F 3) (Y W L : Poly (Alg K) n)
    (linearY : Y.IsHomogeneous 1) (nonzero : Y ≠ 0)
    (linearW : W.IsHomogeneous 1) (linearL : L.IsHomogeneous 1) :
    ¬ ∀ x : Vec (Alg K) n, eval x Y = 0 → eval x (geometric F) = (eval x W)^2 * eval x L := by
  intro van
  have primeY := (irreducible_of_totalDegree_eq_one (linearY.totalDegree nonzero) (by
    intro a h
    apply isUnit_iff_ne_zero.mpr
    rintro rfl
    exact nonzero (MvPolynomial.ext Y 0 fun d ↦ by simpa using h d))).prime
  let I := Ideal.span {Y}
  have prime : I.IsPrime := (Ideal.span_singleton_prime nonzero).mpr primeY
  let G := geometric F - W^2*L
  have on : G ∈ vanishingIdeal (Alg K) (zeroLocus (Alg K) I) := by
    intro x hx
    have hy : eval x Y = 0 := hx _ (Ideal.mem_span_singleton_self Y)
    simp [G,van x hy]
  rw [vanishingIdeal_zeroLocus_eq_radical,prime.radical] at on
  obtain ⟨Q,hQ⟩ := Ideal.mem_span_singleton.mp on
  have powers : (W^2*L).IsHomogeneous 3 := by simpa only [sq] using (linearW.mul linearW).mul linearL
  have hom : G.IsHomogeneous 3 := (cubic.map _).sub powers
  have coeff : G = homogeneousComponent 2 Q * Y := by
    have h := congrArg (homogeneousComponent 3) (hQ.trans (mul_comm Y Q))
    simpa only [homogeneousComponent_eq_self hom,component_mul_form linearY,ite_eq_left (by decide : 1 ≤ 3)] using h
  have atOrigin {d : ℕ} {P : Poly (Alg K) n} (pos : 0 < d) (h : P.IsHomogeneous d) : eval 0 P = 0 := by
    rw [eval_zero]; exact h.coeff_eq_zero (d := 0) (by simpa using pos.ne)
  apply codimThree_excludes_repeatedBoundary codim Y W (homogeneousComponent 2 Q) L
    (atOrigin (by decide) linearY) (atOrigin (by decide) linearW) (atOrigin (by decide) (homogeneousComponent_mem _ _))
  rw [mul_comm Y,← coeff,show G = _ from rfl,sub_add_cancel]

end DimensionGrowth
