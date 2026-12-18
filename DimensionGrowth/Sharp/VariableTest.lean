/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.FramePlane
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d e r : ℕ} {f g : Vec k n → k}

variable [Infinite k]


theorem movingEval {P : Vec k n → Poly k m} (cap : ∀ z, (P z).totalDegree ≤ e)
    (val : ∀ y, Deg d (fun z ↦ eval y (P z))) {x : Vec k n → Vec k m} (b : Coords r x) :
    Deg (d+e*r) (fun z ↦ eval (x z) (P z)) := by
  let S := restrictTotalDegree (Fin m) k e
  let q (z) : S := ⟨P z,(mem_restrictTotalDegree ..).mpr (cap z)⟩
  let a (w : Vec k m) := (aeval w : Poly k m →ₐ[k] k).toLinearMap.comp S.subtype
  have sep (v : S) (h : ∀ i, a i v = 0) : v = 0 := by
    apply Subtype.ext
    apply MvPolynomial.funext
    intro y
    change eval y v.val = eval y 0
    rw [map_zero,←aeval_eq_eval]
    exact h y
  have h (w) : Deg d (fun z ↦ a w (q z)) := by
    change Deg d (fun z ↦ aeval w (P z))
    simpa only [aeval_eq_eval] using val w

  let B := Module.finBasis k S
  have eq (z) : eval (x z) (P z) = ∑ i, B.repr (q z) i * eval (x z) (B i).val := by
    have E := congrArg (fun v : S ↦ eval (x z) v.val) (B.sum_repr (q z))
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,smul_eval,q] using E.symm
  simp only [eq]
  apply Deg.sum
  intro i _
  have c := fromSamples a sep q h (B.coord i)
  have v : (B i).val.totalDegree ≤ e := (mem_restrictTotalDegree ..).mp (B i).property
  exact c.mul (Deg.test v b)

theorem firstCoeff (P : Poly k m) (x u : Vec k m) :
    (linePoly P x u).coeff 1 = J P x u := by
  obtain ⟨p,ev,der⟩ := affineLine_polar_evaluation P x u
  have e : linePoly P x u = p := Polynomial.funext fun t ↦ by rw [ev,atLine]
  have h := der 0
  rw [←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative,zero_smul,add_zero] at h
  simpa [e,J] using h

theorem movingJ {P : Vec k n → Poly k m} (cap : ∀ z, (P z).totalDegree ≤ e)
    (val : ∀ y, Deg d (fun z ↦ eval y (P z))) {x v : Vec k n → Vec k m}
    (b : Coords r x) (c : Coords r v) :
    Deg (d+e*r) (fun z ↦ J (P z) (x z) (v z)) := by
  simp only [←firstCoeff]
  apply univariateCoeff (e:=e)
  · exact fun z ↦ (boundLine ..).trans (cap z)
  intro t
  simp only [atLine]
  exact movingEval cap val (b.along c t)

theorem Coords.up {x : Vec k n → Vec k m} (a : Coords r x) (le : r ≤ d) : Coords d x :=
  fun i ↦ (a i).up le

theorem Coords.fixed (x : Vec k m) : Coords d (fun _ : Vec k n ↦ x) :=
  fun _ ↦ Deg.const _

theorem Coords.scale {x : Vec k n → Vec k m} (a : Coords r x) (h : Deg d f) :
    Coords (d+r) (fun z ↦ f z • x z) := fun i ↦ h.mul (a i)

theorem Coords.sub {x y : Vec k n → Vec k m} (a : Coords r x) (b : Coords r y) :
    Coords r (fun z ↦ x z-y z) := fun i ↦ (a i).sub (b i)

theorem Coords.add {x y : Vec k n → Vec k m} (a : Coords r x) (b : Coords r y) :
    Coords r (fun z ↦ x z+y z) := fun i ↦ (a i).add (b i)

theorem Coords.dot {x : Vec k n → Vec k m} (a : Coords r x) (y : Vec k m) :
    Deg r (fun z ↦ y ⬝ᵥ x z) := by
  simp only [←evLin]
  simpa only [one_mul] using Deg.test (linHom y).totalDegree_le a

end DimensionGrowth.SharpTest
