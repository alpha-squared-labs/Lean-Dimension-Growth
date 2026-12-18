/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.QuadraticMap
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}
variable {a : Vec k n}

def curved (F : Poly k n) (x : Vec k n) :=
  ∃ z : Vec k n, J F x z = 0 ∧ eval z (second F x) ≠ 0

theorem primeLinear {h : Vec k n} (ne : h ≠ 0) : Prime (linForm h) := by
  suffices Irreducible (linForm h) from this.prime
  by_contra bad
  obtain ⟨i,j,_,_,hi,hj,e,_⟩ := splitPure (linHom h) (linNz ne) (by decide) bad
  omega

theorem onlyPower (pr : Prime P) (dvd : G ∣ P^d) (avoid : ¬P ∣ G) : IsUnit G := by
  induction d with
  | zero => exact isUnit_of_dvd_one (by simpa using dvd)
  | succ d ih =>
    apply ih
    obtain ⟨A,e⟩ := dvd
    rw [pow_succ'] at e
    obtain ⟨B,rfl⟩ := (pr.dvd_or_dvd (show P ∣ G*A by rw [←e];exact dvd_mul_right ..)).resolve_left avoid
    exact ⟨B,mul_left_cancel₀ pr.ne_zero (e.trans (by ring))⟩

namespace Centre

variable [CharZero k] (c : Centre F x a)
include c

theorem noEll (hit : curved F x) : ¬ell F x ∣ imageFive F x a := by
  obtain ⟨z,hz,nz⟩ := hit
  rintro ⟨R,r⟩
  have e := c.shiftFive z 1
  dsimp only at e
  rw [r,map_mul,map_mul,evEll,evEll,c.lineShift,hz,bendEval,hz] at e
  apply pow_ne_zero 2 nz
  linear_combination -e

theorem pullTwice (G : Poly k n) (hom : G.IsHomogeneous d) :
    pull (transPolys F x a (-1)) (pull (transPolys F x a 1) G) = ((ell F x)^3)^d * G := by
  apply MvPolynomial.funext
  intro z
  have eq := c.inverse z (-1)
  rw [neg_neg] at eq
  rw [evPull,transEval,evPull,transEval,eq,hom.eval_smul,map_mul,map_pow,map_pow,evEll]

theorem backPower (hom : G.IsHomogeneous d)
    (dvd : pull (transPolys F x a 1) G ∣ (ell F x)^6) : G ∣ (ell F x)^12 := by
  have e : pull (transPolys F x a (-1)) ((ell F x)^6) = (ell F x)^12 := by
    apply MvPolynomial.funext
    intro z
    rw [evPull,transEval,map_pow,map_pow,evEll,evEll,c.lineTrans,←pow_mul]
  rw [←e]
  have h : pull (transPolys F x a (-1)) (pull (transPolys F x a 1) G) ∣
      pull (transPolys F x a (-1)) ((ell F x)^6) :=
    map_dvd (aeval (transPolys F x a (-1))) dvd
  rw [c.pullTwice G hom] at h
  exact dvd_trans (dvd_mul_left ..) h

theorem noSmallFactor (hit : curved F x) (pos : 0 < d) (hom : G.IsHomogeneous d)
    (fac : G ∣ imageFive F x a) (dvd : pull (transPolys F x a 1) G ∣ (ell F x)^6) : False := by
  have unit := onlyPower (primeLinear c.sm) (c.backPower hom dvd) (fun h ↦ c.noEll hit (h.trans fac))
  have hd := hom.totalDegree unit.ne_zero
  have := unitDegree unit
  omega

theorem fiveIrred (irr : Irreducible F) (hit : curved F x) : Irreducible (imageFive F x a) := by
  by_contra bad
  have nz : imageFive F x a ≠ 0 := fun h ↦ c.noEll hit (by rw [h];exact dvd_zero _)
  obtain ⟨i,j,A,B,hi,hj,_,ha,hb,fac⟩ := splitPure (fiveHom c.hom x a) nz (by decide) bad
  let φ : Poly k n →ₐ[k] Poly k n := aeval (transPolys F x a 1)
  have eq : φ A * φ B = (ell F x)^6 * F := by rw [←map_mul,←fac];exact c.forwardEq
  have div : F ∣ φ A * φ B := by rw [eq];exact dvd_mul_left ..
  rcases irr.prime.dvd_or_dvd div with ⟨R,r⟩ | ⟨R,r⟩
  · apply c.noSmallFactor hit hj hb (by rw [fac];exact dvd_mul_left ..)
    exact ⟨R,mul_right_cancel₀ irr.ne_zero (eq.symm.trans (by rw [r];unfold φ pull;ring))⟩
  · apply c.noSmallFactor hit hi ha (by rw [fac];exact dvd_mul_right ..)
    exact ⟨R,mul_right_cancel₀ irr.ne_zero (eq.symm.trans (by rw [r];unfold φ pull;ring))⟩

end Centre

end DimensionGrowth.SharpTest

