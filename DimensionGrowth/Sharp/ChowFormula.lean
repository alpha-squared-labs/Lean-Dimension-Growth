/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.QuadraticChart
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type} {n a r : ℕ}

def rawParam (y : Vec k 4) (Q : Poly k 4) (j : ConicTestGrid) :=
  let v : Vec k 4 := quadraticGridPoint j.1
  let w : Vec k 4 := quadraticGridPoint j.2
  eval (dot y v • w - dot y w • v) Q

theorem PlaneCurve.raw (C : PlaneCurve k) (e : Fin (r+1) ≃ ConicTestGrid) (j : Fin (r+1)) :
    C.grid e j = rawParam C.y C.Q (e j) := C.value _ _

variable {q : Vec k n → Vec k a} {x y : Vec k n → Vec k 4}
  {c : Vec k n → Vec k 1} {u : Vec k n → Vec k (r+1)} (B : QuadChart k a)

theorem rawTest (h : Coords 1 q) (v : Coords 1 y) (j : ConicTestGrid) :
    Deg 3 fun z ↦ rawParam (y z) (quadratic B (q z)) j := by
  have dotVal (w : Vec k 4) : Deg 1 (fun z ↦ dot (y z) w) :=
    Deg.sum (p:=fun z i ↦ y z i * w i) Finset.univ (fun i _ ↦ (v i).right (w i))
  let s := quadraticGridPoint (k:=k) j.1
  let t := quadraticGridPoint (k:=k) j.2
  exact qVal B h (((Coords.fixed (d:=0) t).scale (dotVal s)).sub
    ((Coords.fixed (d:=0) s).scale (dotVal t)))

def tested (F : Poly k 4) (e : Fin (r+1) ≃ ConicTestGrid)
    (u : Vec k (r+1)) (x y : Vec k 4) (Q : Poly k 4) (c : Vec k 1) :=
  y ≠ 0 ∧ c 0 ≠ 0 ∧ locus y Q x ∧
    (∀ w, locus y Q w → eval w F = 0 ∧
      (w ≠ 0 → LinearIndependent k ![y,gradientAt Q w])) ∧
    ∀ j, u j = c 0 * rawParam y Q (e j)

theorem testedUniform {F : ι → Poly k 4} {d : ℕ} (cap : ∀ i, (F i).totalDegree ≤ d)
    (e : Fin (r+1) ≃ ConicTestGrid) (h : Coords 1 q) (v : Coords 1 y)
    (w : Coords 1 x) (t : Coords 1 c) (s : Coords 1 u) :
    Uniform fun i z ↦ tested (F i) e (u z) (x z) (y z) (quadratic B (q z)) (c z) := by
  unfold tested
  refine (Uniform.vector v).neg.both ((Uniform.fixed (t 0)).neg.both
    ((locusTest B h v w).both (Uniform.both ?_ ?_)))
  · apply Uniform.allVec
    have m : Coords 1 (fun z : Vec k (n+4) ↦ (lastPart z : Vec k 4)) := Coords.self.snd
    exact (locusTest B h.head v.head m).imp
      ((Uniform.zero (f:=fun i z ↦ eval (lastPart z) (F i)) (fun i ↦ Deg.test (cap i) m)).both
        ((Uniform.vector m).neg.imp (independentTest B h.head v.head m)))
  apply Uniform.each
  intro j
  exact (Uniform.fixed (((s j).up (show 1 ≤ 4 by decide)).sub
    ((t 0).mul (rawTest B h v (e j))))).congr fun _ _ ↦ sub_eq_zero

end DimensionGrowth.SharpTest

