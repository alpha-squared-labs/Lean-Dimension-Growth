/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.VariableTest
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d e r : ℕ} {f g : Vec k n → k}

def ready (F : Poly k n) (y : Vec k n) (w : Vec k (4*n)) :=
  J F y (rows w 0) ≠ 0 ∧ Irreducible (linearPullback (planeMap F y w) F)

def tangentBound (e d r : ℕ) := ((e+1)*e+1)*(d+e*(d+e*r+1))+(d+e*r)

theorem Coords.row {w : Vec k m → Vec k (4*n)} (hw : Coords 1 w) (i : Fin 4) :
    Coords 1 (fun z ↦ rows (w z) i) := fun j ↦ hw _

theorem planeCoords [Infinite k] {w : Vec k m → Vec k (4*n)} {P : Vec k m → Poly k n}
    {y : Vec k m → Vec k n} (hw : Coords 1 w) (hy : Coords r y) (hr : 1 ≤ r)
    (cap : ∀ z, (P z).totalDegree ≤ e) (dP : ∀ v, Deg d (fun z ↦ eval v (P z))) (t : Vec k 3) :
    Coords (d+e*r+1) (fun z ↦ planeMap (P z) (y z) (w z) t) := by
  have b (j : Fin 4) := movingJ cap dP hy ((hw.row j).up hr)
  have u (i : Fin 3) := ((hw.row i.succ).scale (b 0)).sub ((hw.row 0).scale (b i.succ))
  intro j
  simp only [planeMap,ternarySum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Deg.sum
  intro i _
  exact ((u i) j).left (t i)

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpTangentExclusion : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n m e d r : ℕ}
    {w : Vec k m → Vec k (4*n)} {P : Vec k m → Poly k n} {y : Vec k m → Vec k n},
    2 ≤ e → 1 ≤ r → Coords 1 w → Coords r y → (∀ z, (P z).IsHomogeneous e) →
    (∀ v, Deg d (fun z ↦ eval v (P z))) → ∀ b, ready (P b) (y b) (w b) →
      ∃ R : Poly k m, R.totalDegree ≤ tangentBound e d r ∧ eval b R ≠ 0 ∧
        ∀ z, eval z R ≠ 0 → ¬containedLine (P z) (spaceOf (w z)) (y z)

theorem Result.sharpTangentExclusion : Claim.sharpTangentExclusion := by
  intro k _ _ _ n m e d r w P y lo hr hw hy hom dP b hit
  have cap := fun z ↦ (hom z).totalDegree_le
  let G (z) := linearPullback (planeMap (P z) (y z) (w z)) (P z)
  have v (t : Vec k 3) : Deg (d+e*(d+e*r+1)) (fun z ↦ eval t (G z)) := by
    simp only [G,eval_linearPullback]
    exact movingEval cap dP (planeCoords hw hy hr cap dP t)
  obtain ⟨A,nz,deg,test⟩ := sharpParametricPlane G b lo
    (fun z ↦ homogeneous_linearPullback _ (hom z)) hit.2 v
  obtain ⟨B,db,eq⟩ := movingJ cap dP hy ((hw.row 0).up hr)
  refine ⟨A*B,(totalDegree_mul ..).trans (Nat.add_le_add deg db),?_,?_⟩
  · rw [map_mul,eq]; exact mul_ne_zero nz hit.1
  intro z hz
  rw [map_mul,eq] at hz
  exact noLineAt (hom z) lo (right_ne_zero_of_mul hz) (test z (left_ne_zero_of_mul hz))

end DimensionGrowth
