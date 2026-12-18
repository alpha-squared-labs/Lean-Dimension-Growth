/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ScaledQuintic
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}
variable [CharZero k] {a : Vec k n}

variable {X Y : Vec k m → Vec k n}

theorem jetDegree (hom : F.IsHomogeneous 4) (hx : Coords 1 X) (hy : Coords 1 Y) :
    Deg 4 (fun z ↦ J F (X z) (Y z)) :=
  movingJ (P:=fun _ ↦ F) (d:=0) (fun _ ↦ hom.totalDegree_le) (fun _ ↦ Deg.const _) hx hy

theorem secondDegree (hom : F.IsHomogeneous 4) (hx : Coords 1 X) (hy : Coords 1 Y) :
    Deg 7 (fun z ↦ eval (Y z) (second F (X z))) := by
  have b := movingJ (P:=fun z ↦ polar F (X z))
    (fun z ↦ (homPolar hom _).totalDegree_le) (fun y ↦ jetDegree hom (Coords.fixed y) hx) hy hx
  simpa only [second,map_mul,eval_C,J] using b.left ((2:k)⁻¹)

theorem bendDegree (hom : F.IsHomogeneous 4) (hx : Coords 1 X) (hy : Coords 1 Y) (a : Vec k n) :
    Deg 8 (fun z ↦ eval (Y z) (bend' F (X z) a)) := by
  simp only [bend'Val]
  exact ((hx.dot a).mul (secondDegree hom hx hy)).sub
    ((((hy.dot a).mul (jetDegree hom hx hy)).left 3).up (by decide))

theorem quinticDegree (hom : F.IsHomogeneous 4) (hx : Coords 1 X) (a y : Vec k n) :
    Deg 16 (fun z ↦ eval y (five' F (X z) a)) := by
  have b := bendDegree hom hx (Coords.fixed y) a
  have s := hx.dot a
  simp only [five'Val]
  have p := (s.pow 3).mul ((jetDegree hom hx (Coords.fixed y)).right (eval y F))
  have q := (s.pow 2).mul (b.mul (jetDegree hom (Coords.fixed y) hx))
  exact ((p.up (by decide : 1*3+4 ≤ 16)).sub (q.up (by decide))).add
    (((b.pow 2).left (a ⬝ᵥ y)).left 3)

theorem pointDegree (hom : F.IsHomogeneous 4) (hx : Coords 1 X) (hy : Coords 1 Y) (a : Vec k n) :
    Coords 9 (fun z ↦ point' F (X z) a (Y z)) := by
  have left := hy.scale ((hx.dot a).mul (jetDegree hom hx hy))
  exact (left.up (by decide : 1+4+1 ≤ 9)).add (hx.scale (bendDegree hom hx hy a))

end DimensionGrowth.SharpTest

