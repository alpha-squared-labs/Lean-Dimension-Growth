/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TwoNormalTernaryTest
import Mathlib.LinearAlgebra.Matrix.Dual

/-! A four-dimensional linear space of two-row frames. In the five
coordinates transverse to a fixed ternary section the second row is the
first row shifted one place. Every nonzero parameter has row rank two. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

def shiftedNormalRow (i : Fin 2) : Vec k 4 →ₗ[k] Vec k 5 :=
  let p (j : Fin 4) := LinearMap.proj (R := k) (φ := fun _ : Fin 4 ↦ k) j
  LinearMap.pi (if i = 0 then ![p 0,p 1,p 2,p 3,0] else ![0,p 0,p 1,p 2,p 3])

def twoNormalPencil (q : Vec k 8 →ₗ[k] Vec k 5) : Vec k 4 →ₗ[k] Vec k 16 :=
  LinearMap.pi fun j ↦ let p : Fin 2 × Fin 8 := finProdFinEquiv.symm j
    (dotProductEquiv k _ (q (Pi.single p.2 1))).comp (shiftedNormalRow p.1)

theorem twoNormalPencil_row (q : Vec k 8 →ₗ[k] Vec k 5) (t : Vec k 4) (i : Fin 2) (v : Vec k 8) :
    normalPairRow (twoNormalPencil q t) i v = shiftedNormalRow i t ⬝ᵥ q v := by
  have eq : normalPairRow (twoNormalPencil q t) i = (dotProductEquiv k _ (shiftedNormalRow i t)).comp q := by
    apply (Pi.basisFun k (Fin 8)).ext
    intro j
    simp [normalPairRow,twoNormalPencil,dotProduct_comm]
  exact DFunLike.congr_fun eq v

private theorem rowOnAxis (q : Vec k 8 →ₗ[k] Vec k 5) (e : Fin 5 → Vec k 8)
    (lift : ∀ j, q (e j) = Pi.single j 1) (t : Vec k 4) (i : Fin 2) (j : Fin 5) :
    normalPairRow (twoNormalPencil q t) i (e j) = shiftedNormalRow i t j := by
  rw [twoNormalPencil_row,lift]
  simp

theorem twoNormalPencil_injective (q : Vec k 8 →ₗ[k] Vec k 5) (e : Fin 5 → Vec k 8)
    (lift : ∀ j, q (e j) = Pi.single j 1) : Function.Injective (twoNormalPencil q) := by
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro t zero
  funext j
  have h := rowOnAxis q e lift t 0 j.castSucc
  rw [zero] at h
  have van : normalPairRow (0 : Vec k 16) 0 (e j.castSucc) = 0 := by simp [normalPairRow,dotProduct]
  rw [van] at h
  fin_cases j <;> exact h.symm

theorem twoNormalPencil_nonzeroMinor (q : Vec k 8 →ₗ[k] Vec k 5) (e : Fin 5 → Vec k 8)
    (lift : ∀ j, q (e j) = Pi.single j 1) (t : Vec k 4) (nonzero : t ≠ 0) :
    ∃ i : Fin 4, eval (twoNormalPencil q t) (pairMinor (e i.castSucc) (e i.succ)) ≠ 0 := by
  by_contra bad
  have vanish (i : Fin 4) : shiftedNormalRow (k := k) 0 t i.castSucc * shiftedNormalRow 1 t i.succ -
      shiftedNormalRow 0 t i.succ * shiftedNormalRow 1 t i.castSucc = 0 := by
    have h : eval (twoNormalPencil q t) (pairMinor (e i.castSucc) (e i.succ)) = 0 :=
      not_ne_iff.mp (fun ne ↦ bad ⟨i,ne⟩)
    rw [pairMinor_value (n := 8)] at h
    simpa only [rowOnAxis q e lift] using h
  have first := vanish 0
  have second := vanish 1
  have third := vanish 2
  have fourth := vanish 3
  change t 0*t 0-t 1*0 = 0 at first
  change t 1*t 1-t 2*t 0 = 0 at second
  change t 2*t 2-t 3*t 1 = 0 at third
  change t 3*t 3-0*t 2 = 0 at fourth
  have a : t 0 = 0 := by simpa using first
  have b : t 1 = 0 := by simpa [a] using second
  have c : t 2 = 0 := by simpa [b] using third
  have d : t 3 = 0 := by simpa using fourth
  exact nonzero (funext fun i ↦ by fin_cases i <;> assumption)

end DimensionGrowth
