/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Coordinates for the affine multiplier space and its equation sections.
Quotienting by a slope commutes with adjoining all remaining variables. -/
@[expose] public noncomputable section
open Polynomial
namespace DimensionGrowth.BettiPhaseGraph
set_option backward.isDefEq.respectTransparency false

variable {L : Type} [CommRing L] (S : CommAlgCat.{0} L)

/-- The coordinate algebra of affine `r`-space over the parameter algebra. -/
def multiplierRing : ℕ → CommAlgCat.{0} L
  | 0 => S
  | r+1 => .of L (Polynomial (multiplierRing r))

def multiplierGround : (r : ℕ) → S →ₐ[L] multiplierRing S r
  | 0 => AlgHom.id _ _
  | r+1 => (CAlgHom (R := L) (A := multiplierRing S r)).comp (multiplierGround r)

variable {S} {A : CommAlgCat.{0} L}

def multiplierRingMap (f : S →ₐ[L] A) : (r : ℕ) → multiplierRing S r →ₐ[L] multiplierRing A r
  | 0 => f
  | r+1 => mapAlgHom (multiplierRingMap f r)

theorem multiplierRingMap_ground (f : S →ₐ[L] A) (r : ℕ) (x : S) :
    multiplierRingMap f r (multiplierGround S r x) = multiplierGround A r (f x) := by
  induction r with
  | zero => rfl
  | succ r ih => exact (map_C _).trans (congrArg C ih)

theorem multiplierRingMap_surjective (f : S →ₐ[L] A) (hf : Function.Surjective f) (r : ℕ) :
    Function.Surjective (multiplierRingMap f r) := by
  induction r with
  | zero => exact hf
  | succ r ih => exact map_surjective _ ih

theorem multiplierRingMap_ker (f : S →ₐ[L] A) (a : S)
    (hf : RingHom.ker f.toRingHom = Ideal.span ({a} : Set S)) (r : ℕ) :
    RingHom.ker (multiplierRingMap f r).toRingHom =
      Ideal.span ({multiplierGround S r a} : Set (multiplierRing S r)) := by
  induction r with
  | zero => exact hf
  | succ r ih =>
    change RingHom.ker (mapRingHom ((multiplierRingMap f r).toRingHom)) = Ideal.span {C (multiplierGround S r a)}
    rw [ker_mapRingHom, ih, Ideal.map_span, Set.image_singleton]

/-- The single phase `b + ∑ aᵢYᵢ` written in iterated polynomial coordinates. -/
def multiplierLinearPhase : (r : ℕ) → (Fin r → S) → S → multiplierRing S r
  | 0, _, b => b
  | r+1, a, b =>
    C (multiplierGround S r (a 0)) * X + C (multiplierLinearPhase r (fun i ↦ a i.succ) b)

theorem multiplierRingMap_phase (f : S →ₐ[L] A) (r : ℕ) (a : Fin r → S) (b : S) :
    multiplierRingMap f r (multiplierLinearPhase r a b) = multiplierLinearPhase r (fun i ↦ f (a i)) (f b) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change Polynomial.map _ (C _ * X + C _) = C _ * X + C _
    rw [Polynomial.map_add, Polynomial.map_mul, map_C, map_X, map_C]
    exact congrArg₂ (· + ·) (congrArg (fun x ↦ C x * X) (multiplierRingMap_ground f r _))
      (congrArg C (ih _))

abbrev multiplierSection (S : CommAlgCat.{0} L) (a : S) : CommAlgCat.{0} L :=
  .of L (S ⧸ Ideal.span ({a} : Set S))

abbrev multiplierSectionMap (S : CommAlgCat.{0} L) (a : S) : S →ₐ[L] multiplierSection S a :=
  Ideal.Quotient.mkₐ L _

/-- The successive scheme-theoretic zero sections. -/
def multiplierZeroRing : (r : ℕ) → (S : CommAlgCat.{0} L) → (Fin r → S) → CommAlgCat.{0} L
  | 0, S, _ => S
  | r+1, S, a => multiplierZeroRing r (multiplierSection S (a 0)) (fun i ↦ multiplierSectionMap S (a 0) (a i.succ))

def multiplierZeroMap : (r : ℕ) → (S : CommAlgCat.{0} L) → (a : Fin r → S) → S →ₐ[L] multiplierZeroRing r S a
  | 0, S, _ => AlgHom.id L S
  | r+1, S, a => (multiplierZeroMap r _ (fun i ↦ multiplierSectionMap S (a 0) (a i.succ))).comp (multiplierSectionMap S (a 0))

theorem multiplierZeroMap_surjective (r : ℕ) (S : CommAlgCat.{0} L) (a : Fin r → S) :
    Function.Surjective (multiplierZeroMap r S a) := by
  induction r generalizing S with
  | zero => exact Function.surjective_id
  | succ r ih => exact (ih _ _).comp Ideal.Quotient.mk_surjective

/-- The successive zero sections cut out exactly the ideal of the original
simultaneous equations, including their nilpotent structure. -/
theorem multiplierZeroMap_ker (r : ℕ) (S : CommAlgCat.{0} L) (a : Fin r → S) :
    RingHom.ker (multiplierZeroMap r S a).toRingHom = Ideal.span (Set.range a) := by
  induction r generalizing S with
  | zero =>
    simp only [Set.range_eq_empty, Ideal.span_empty]
    exact (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
  | succ r ih =>
    let q := multiplierSectionMap S (a 0)
    let t : Fin r → S := fun i ↦ a i.succ
    change Ideal.comap q.toRingHom (RingHom.ker (multiplierZeroMap r _ (q ∘ t)).toRingHom) = _
    rw [ih]
    have eq : Ideal.span (Set.range (q ∘ t)) = Ideal.map q.toRingHom (Ideal.span (Set.range t)) := by
      rw [Ideal.map_span, Set.range_comp]
      rfl
    rw [eq, Ideal.comap_map_of_surjective q.toRingHom (show Function.Surjective q from Ideal.Quotient.mk_surjective), Fin.range_fin_succ, Ideal.span_insert]
    change _ ⊔ RingHom.ker (Ideal.Quotient.mk _) = _
    rw [Ideal.mk_ker, sup_comm]
    rfl

end DimensionGrowth.BettiPhaseGraph
