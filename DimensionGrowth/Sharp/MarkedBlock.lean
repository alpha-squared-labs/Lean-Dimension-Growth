/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.MarkedRoot
public import TauCeti.RingTheory.MvPolynomial.LineRestriction
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d e r : ℕ}

def linePoly (P : Poly k n) (w u : Vec k n) : Polynomial k :=
  aeval (fun i ↦ Polynomial.C (w i)+Polynomial.C (u i)*Polynomial.X) P

theorem atLine (P : Poly k n) (w u : Vec k n) (t : k) :
    (linePoly P w u).eval t = eval (w+t • u) P := eval_aeval_C_add_C_mul_X ..

theorem boundLine (P : Poly k n) (w u : Vec k n) :
    (linePoly P w u).natDegree ≤ P.totalDegree :=
  P.natDegree_eval₂_C_add_C_mul_X_le (RingHom.id k) w u

def blockBound (d : ℕ) := (4*d+5)*max 4 d

def Coords (d : ℕ) (b : Vec k m → Vec k n) := ∀ i, Deg d (fun z ↦ b z i)

theorem Coords.append {b : Vec k m → Vec k n} {u : Vec k m → Vec k r}
    (hb : Coords d b) (hu : Coords d u) : Coords d (fun z ↦ Fin.append (b z) (u z)) := by
  intro i
  cases i using Fin.addCases with
  | left j => simp only [Fin.append_left];exact hb _
  | right j => simp only [Fin.append_right];exact hu _

theorem Coords.self : Coords 1 (fun z : Vec k m ↦ z) := fun i ↦ Deg.coord i

theorem Coords.along {b u : Vec k m → Vec k n} (hb : Coords d b) (hu : Coords d u) (t : k) :
    Coords d (fun z ↦ b z + t • u z) := fun i ↦ (hb i).add ((hu i).left t)

theorem appendAlong (z : Vec k m) (x u : Vec k n) (t : k) :
    Fin.append z x + t • Fin.append (0 : Vec k m) u = Fin.append z (x+t • u) := by
  ext i
  cases i using Fin.addCases <;> simp

theorem removeBlock [IsAlgClosed k] {F : Poly k n} (hom : F.IsHomogeneous 4)
    {P : Poly k (m+n)} (cap : P.totalDegree ≤ d)
    {b u : Vec k m → Vec k n} (hb : Coords 1 b) (hu : Coords 1 u)
    {z : Vec k m} (on : eval (b z) F = 0) (out : eval (u z) F ≠ 0)
    (hit : eval (Fin.append z (b z)) P ≠ 0) :
    ∃ R : Poly k m, R.totalDegree ≤ blockBound d ∧ eval z R ≠ 0 ∧
      ∀ w, eval w R ≠ 0 → ∃ t : k, eval (b w+t • u w) F = 0 ∧
        eval (Fin.append w (b w+t • u w)) P ≠ 0 := by
  let f (w) := linePoly F (b w) (u w)
  let p (w) := linePoly P (Fin.append w (b w)) (Fin.append (0 : Vec k m) (u w))
  have df (t : k) : Deg (max 4 d) (fun w ↦ (f w).eval t) := by
    simp only [f,atLine]
    exact (Deg.test hom.totalDegree_le (hb.along hu t)).up (by omega)
  have dp (t : k) : Deg (max 4 d) (fun w ↦ (p w).eval t) := by
    simp only [p,atLine,appendAlong]
    exact (Deg.test cap (Coords.self.append (hb.along hu t))).up (by omega)
  have lead : (f z).coeff 4 ≠ 0 := by
    unfold f linePoly
    rwa [coeff_aeval_C_add_C_mul_X_of_isHomogeneous hom]
  obtain ⟨R,bound,nz,test⟩ := Result.quarticMarkedRoot f p z
    (fun w ↦ (boundLine ..).trans hom.totalDegree_le) (fun w ↦ (boundLine ..).trans cap)
    df dp (by simpa [f,atLine]) lead (by simpa [p,atLine])
  simp only [f,p,atLine,appendAlong] at test
  exact ⟨R,bound,nz,test⟩

end DimensionGrowth.SharpTest

