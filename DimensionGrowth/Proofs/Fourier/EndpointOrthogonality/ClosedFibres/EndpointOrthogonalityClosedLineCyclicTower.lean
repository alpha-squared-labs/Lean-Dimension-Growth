/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Module.Equiv.Basic

/-! Compatible generators for a projective system of cyclic residue groups.
A surjection sends a generator to a unit multiple of a generator. Lifting
that unit makes an arbitrary coordinate at the next precision compatible. -/
@[expose] public noncomputable section
namespace DimensionGrowth.EndpointOrthogonality

private def multiplyUnit {R : Type*} [CommRing R] (u : Rˣ) : R ≃+ R where
  toFun x := x * u
  invFun x := x * ↑u⁻¹
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_add' x y := add_mul x y _

private theorem residueAction {a b : ℕ} [NeZero b] (h : a ∣ b)
    (g : ZMod b →+ ZMod a) (x : ZMod b) : g x = ZMod.castHom h (ZMod a) x * g 1 := by
  have hx : x.val • (1 : ZMod b) = x := by simp
  nth_rw 1 [← hx]
  rw [map_nsmul, nsmul_eq_mul]
  congr 1
  exact (((ZMod.castHom h (ZMod a)).congr_arg ((ZMod.natCast_zmod_val x).symm)).trans (map_natCast _ _)).symm

/-- Extend any coordinate of the quotient cyclic group to one of the
larger cyclic group through the prescribed surjection. -/
theorem liftClosedLineCyclicCoordinate {a b : ℕ} [NeZero b] (h : a ∣ b)
    {L H : Type*} [AddCommGroup L] [AddCommGroup H] (g : H →+ L)
    (onto : Function.Surjective g) (e : L ≃+ ZMod a) (t : H ≃+ ZMod b) :
    ∃ w : H ≃+ ZMod b, ∀ x, ZMod.castHom h (ZMod a) (w x) = e (g x) := by
  let f := e.toAddMonoidHom.comp (g.comp t.symm.toAddMonoidHom)
  have sur : Function.Surjective f := e.surjective.comp (onto.comp t.symm.surjective)
  obtain ⟨x,hx⟩ := sur 1
  have unit : IsUnit (f 1) := by
    have pair := (residueAction h f x).symm.trans hx
    exact isUnit_iff_exists_inv'.mpr ⟨_,pair⟩
  obtain ⟨v,hv⟩ := unit
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective h v
  refine ⟨t.trans (multiplyUnit u),fun x ↦ ?_⟩
  change ZMod.castHom h _ (t x * (u : ZMod b)) = e (g x)
  have red : ZMod.castHom h _ (u : ZMod b) = f 1 := (congrArg Units.val hu).trans hv
  rw [map_mul,red,← residueAction]
  change e (g (t.symm (t x))) = _
  rw [t.symm_apply_apply]

variable (p : ℕ) [NeZero p] (V : ℕ → Type*) [∀ n, AddCommGroup (V n)]
  (r : ∀ n, V (n+1) →+ V n) (onto : ∀ n, Function.Surjective (r n)) (t : ∀ n, V n ≃+ ZMod (p^n))

/-- Coordinates on all levels whose ordinary reductions agree with the
specified transition maps. The initial and lifted generators are chosen. -/
def closedLineCyclicCoordinates : (n : ℕ) → V n ≃+ ZMod (p^n)
  | 0 => t 0
  | n+1 => (liftClosedLineCyclicCoordinate (pow_dvd_pow p n.le_succ) (r n) (onto n)
    (closedLineCyclicCoordinates n) (t (n+1))).choose

theorem closedLineCyclicCoordinates_step (n : ℕ) (x : V (n+1)) :
    ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p^n))
      (closedLineCyclicCoordinates p V r onto t (n+1) x) =
      closedLineCyclicCoordinates p V r onto t n (r n x) :=
  (liftClosedLineCyclicCoordinate (pow_dvd_pow p n.le_succ) (r n) (onto n)
    (closedLineCyclicCoordinates p V r onto t n) (t (n+1))).choose_spec x

end DimensionGrowth.EndpointOrthogonality
