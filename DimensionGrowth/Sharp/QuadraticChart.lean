/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.UniformFormula
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type} {n a r : ℕ}

abbrev QuadChart (k : Type) [Field k] (a : ℕ) :=
  Vec k a ≃ₗ[k] homogeneousSubmodule (Fin 4) k 2

theorem quadChart_exists (k : Type) [Field k] : ∃ a, Nonempty (QuadChart k a) :=
  ⟨_,⟨(finBasis k (homogeneousSubmodule (Fin 4) k 2)).equivFun.symm⟩⟩

def quadratic (B : QuadChart k a) (t : Vec k a) : Poly k 4 := (B t).val

omit [IsAlgClosed k] [CharZero k] in
theorem qHom (B : QuadChart k a) (t : Vec k a) : (quadratic B t).IsHomogeneous 2 :=
  (B t).property

variable {q : Vec k n → Vec k a} {x y : Vec k n → Vec k 4}
  {c : Vec k n → Vec k 1} (B : QuadChart k a)

theorem qTest (h : Coords 1 q) (u : Vec k 4) : Deg 1 fun z ↦ eval u (quadratic B (q z)) := by
  let L := ((aeval u : Poly k 4 →ₐ[k] k).toLinearMap.comp
    (homogeneousSubmodule (Fin 4) k 2).subtype).comp B.toLinearMap
  exact fromSamples (fun i : Fin a ↦ (LinearMap.proj i : Dual k (Vec k a))) (fun v hv ↦ _root_.funext hv) q h L

theorem qVal (h : Coords 1 q) (w : Coords 1 x) :
    Deg 3 fun z ↦ eval (x z) (quadratic B (q z)) :=
  movingEval (fun z ↦ (qHom B (q z)).totalDegree_le) (qTest B h) w

theorem qGrad (h : Coords 1 q) (w : Coords 1 x) :
    Coords 3 (fun z ↦ gradientAt (quadratic B (q z)) (x z)) := by
  intro i
  have t := movingJ (fun z ↦ (qHom B (q z)).totalDegree_le) (qTest B h)
    w (Coords.fixed (Pi.single i (1 : k)))
  simpa only [Jdot,dotProduct_single,mul_one] using t

def locus (y : Vec k 4) (Q : Poly k 4) (z : Vec k 4) := dot y z = 0 ∧ eval z Q = 0

theorem locusTest (h : Coords 1 q) (v : Coords 1 y) (w : Coords 1 x) :
    Uniform fun (_ : ι) z ↦ locus (y z) (quadratic B (q z)) (x z) :=
  (Uniform.fixed (Deg.sum (p:=fun z i ↦ y z i * x z i) Finset.univ
    (fun i _ ↦ (v i).mul (w i)))).both (Uniform.fixed (qVal B h w))

omit [IsAlgClosed k] [CharZero k] in
theorem Coords.pre {m l d : ℕ} {f : Vec k n → Vec k m} (h : Coords d f)
    {w : Vec k l → Vec k n} (g : Coords 1 w) : Coords d (fun z ↦ f (w z)) := by
  intro i
  obtain ⟨P,cap,val⟩ := h i
  simpa only [val,Nat.mul_one] using Deg.test cap g

omit [IsAlgClosed k] [CharZero k] in
theorem Coords.head {m l d : ℕ} {f : Vec k n → Vec k m} (h : Coords d f) :
    Coords d (fun z : Vec k (n+l) ↦ f (firstPart z)) :=
  h.pre Coords.self.fst

theorem independentTest (h : Coords 1 q) (v : Coords 1 y) (w : Coords 1 x) :
    Uniform fun (_ : ι) z ↦ LinearIndependent k ![y z,gradientAt (quadratic B (q z)) (x z)] := by
  have g := qGrad B h w
  simp only [linearIndependent_fin2]
  refine (Uniform.vector g).neg.both ?_
  let grad (z) := gradientAt (quadratic B (q z)) (x z)
  have H : Uniform fun (_ : ι) z ↦ ∀ t : Vec k 1, t 0 • grad z ≠ y z := by
    apply Uniform.allVec
    have a : Coords 1 (fun z : Vec k (n+1) ↦ lastPart z : Vec k (n+1) → Vec k 1) := Coords.self.snd
    exact (Uniform.vector ((g.head.scale (a 0)).sub (v.head.up (by decide)))).neg.congr
      fun _ _ ↦ by simp only [ne_eq,sub_eq_zero,grad]
  exact H.congr fun _ z ↦ ⟨fun p a ↦ p (fun _ ↦ a),fun p t ↦ p (t 0)⟩

end DimensionGrowth.SharpTest

