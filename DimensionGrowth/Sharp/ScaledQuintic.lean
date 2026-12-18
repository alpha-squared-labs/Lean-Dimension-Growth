/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.LineWitness
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}
variable [CharZero k] {a : Vec k n}

def bend' (F : Poly k n) (x a : Vec k n) :=
  C (a ⬝ᵥ x) * second F x - C 3 * (linForm a * ell F x)

def five' (F : Poly k n) (x a : Vec k n) :=
  C ((a ⬝ᵥ x)^3) * (ell F x * F) -
  C ((a ⬝ᵥ x)^2) * (bend' F x a * polar F x) + C 3 * (linForm a * (bend' F x a)^2)

def point' (F : Poly k n) (x a y : Vec k n) :=
  ((a ⬝ᵥ x) * J F x y) • y + eval y (bend' F x a) • x

theorem bend'Val (F : Poly k n) (x a y : Vec k n) : eval y (bend' F x a) =
    (a ⬝ᵥ x) * eval y (second F x) - 3*(a ⬝ᵥ y * J F x y) := by
  rw [bend',map_sub,map_mul,eval_C,map_mul,eval_C,map_mul,evLin,evEll]

theorem five'Val (F : Poly k n) (x a y : Vec k n) : eval y (five' F x a) =
    (a ⬝ᵥ x)^3 * (J F x y * eval y F) - (a ⬝ᵥ x)^2 * (eval y (bend' F x a)*J F y x) +
      3*(a ⬝ᵥ y*eval y (bend' F x a)^2) := by
  simp only [five',map_add,map_sub,map_mul,map_pow,eval_C,evLin,evEll];rfl

theorem five'Hom (hom : F.IsHomogeneous 4) (x a : Vec k n) :
    (five' F x a).IsHomogeneous 5 := by
  have b : (bend' F x a).IsHomogeneous 2 :=
    ((secondHom hom x).C_mul _).sub (((linHom a).mul (linHom _)).C_mul _)
  exact ((((linHom _).mul hom).C_mul _).sub ((b.mul (homPolar hom x)).C_mul _)).add
    (((linHom a).mul (b.pow 2)).C_mul _)

theorem bendRescale (nz : a ⬝ᵥ x ≠ 0) (F : Poly k n) (y : Vec k n) :
    eval y (bend' F x a) = (a ⬝ᵥ x) * eval y (bend F x ((a ⬝ᵥ x)⁻¹ • a)) := by
  rw [bend'Val,bendEval,smul_dotProduct,smul_eq_mul]
  field_simp
  <;> ring

theorem fiveRescale (nz : a ⬝ᵥ x ≠ 0) (F : Poly k n) (y : Vec k n) :
    eval y (five' F x a) = (a ⬝ᵥ x)^3 * eval y (imageFive F x ((a ⬝ᵥ x)⁻¹ • a)) := by
  rw [five'Val,fiveEval,bendRescale nz,smul_dotProduct,smul_eq_mul]
  field_simp
  <;> ring

theorem pointRescale (nz : a ⬝ᵥ x ≠ 0) (F : Poly k n) (y : Vec k n) :
    point' F x a y = (a ⬝ᵥ x) • transPoint F x ((a ⬝ᵥ x)⁻¹ • a) 1 y := by
  rw [point',transPoint,bendRescale nz,smul_add,one_mul,mul_smul,mul_smul]

theorem fiveNorm (eq : a ⬝ᵥ x = 1) (F : Poly k n) : five' F x a = imageFive F x a := by
  apply MvPolynomial.funext
  intro z
  simpa [eq] using fiveRescale (show a ⬝ᵥ x ≠ 0 by rw [eq];exact one_ne_zero) F z

theorem pointNorm (eq : a ⬝ᵥ x = 1) (F : Poly k n) (y : Vec k n) :
    point' F x a y = transPoint F x a 1 y := by
  simpa [eq] using pointRescale (show a ⬝ᵥ x ≠ 0 by rw [eq];exact one_ne_zero) F y

end DimensionGrowth.SharpTest

