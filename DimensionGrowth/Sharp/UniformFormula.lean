/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ChowGrid
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionStrata
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {ι : Type} {n m d a : ℕ}

def Uniform (p : ι → Vec k n → Prop) := ∃ b, ∀ i, complexity {z | p i z} b

namespace Uniform

variable {p q : ι → Vec k n → Prop}

theorem congr (h : Uniform p) (e : ∀ i z, p i z ↔ q i z) : Uniform q :=
  (show p = q from funext fun i ↦ funext fun z ↦ propext (e i z)) ▸ h

theorem both (h : Uniform p) (g : Uniform q) : Uniform fun i z ↦ p i z ∧ q i z := by
  obtain ⟨b,h⟩ := h
  obtain ⟨c,g⟩ := g
  exact ⟨_,fun i ↦ (h i).inter (g i)⟩

theorem neg (h : Uniform p) : Uniform fun i z ↦ ¬ p i z := by
  obtain ⟨b,h⟩ := h
  obtain ⟨c,g⟩ := constructibleComplement_bound n b
  exact ⟨_,fun i ↦ g k _ (h i)⟩

theorem either (h : Uniform p) (g : Uniform q) : Uniform fun i z ↦ p i z ∨ q i z :=
  (h.neg.both g.neg).neg.congr fun i z ↦ by tauto

theorem imp (h : Uniform p) (g : Uniform q) : Uniform fun i z ↦ p i z → q i z :=
  (h.both g.neg).neg.congr fun i z ↦ by tauto

theorem zero {f : ι → Vec k n → k} (h : ∀ i, Deg d (f i)) :
    Uniform fun i z ↦ f i z = 0 := by
  refine ⟨n+(d+1)+1,fun i ↦ ?_⟩
  obtain ⟨F,cap,val⟩ := h i
  let U : Chart k n := ⟨[F],[]⟩
  have eq : {z | f i z = 0} = U.carrier := by ext z; simp [U,Chart.carrier,val]
  rw [eq]
  exact Chart.complexity_carrier (by simp [U,Chart.bounded]; omega)

theorem fixed {f : Vec k n → k} (h : Deg d f) :
    Uniform fun (_ : ι) z ↦ f z = 0 := zero (f:=fun _ ↦ f) fun _ ↦ h

theorem each {α : Type} [Fintype α] {f : ι → Vec k n → α → Prop}
    (h : ∀ j, Uniform fun i z ↦ f i z j) : Uniform fun i z ↦ ∀ j, f i z j := by
  suffices all : ∀ s : Finset α, Uniform fun i z ↦ ∀ j ∈ s, f i z j by
    simpa using all Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact (fixed (d:=0) (Deg.const (0 : k))).congr fun _ _ ↦ by simp
  | insert j s _ ih => exact ((h j).both ih).congr fun _ _ ↦ by simp

theorem vector {f : Vec k n → Vec k m} (h : Coords d f) :
    Uniform fun (_ : ι) z ↦ f z = 0 := by
  simp only [funext_iff,Pi.zero_apply]
  apply each
  exact fun i ↦ fixed (h i)

variable [IsAlgClosed k]

theorem someVec {p : ι → Vec k n → Vec k m → Prop}
    (h : Uniform fun i (z : Vec k (n+m)) ↦ p i (firstPart z) (lastPart z)) :
    Uniform fun i z ↦ ∃ y, p i z y := by
  obtain ⟨b,h⟩ := h
  obtain ⟨c,g⟩ := nonemptyFibre_complexity n m b
  exact ⟨c,fun i ↦ by simpa using g k _ (h i)⟩

theorem allVec {p : ι → Vec k n → Vec k m → Prop}
    (h : Uniform fun i (z : Vec k (n+m)) ↦ p i (firstPart z) (lastPart z)) :
    Uniform fun i z ↦ ∀ y, p i z y :=
  (someVec (p:=fun i z y ↦ ¬ p i z y) h.neg).neg.congr fun _ _ ↦ by simp

end Uniform

end DimensionGrowth.SharpTest

