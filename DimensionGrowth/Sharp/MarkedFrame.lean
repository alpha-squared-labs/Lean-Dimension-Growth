/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.MarkedBlock
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d e r : ℕ}

def pack (w : Vec k m) (x y : Vec k n) := Fin.append (Fin.append w x) y

def firstPart (x : Vec k (m+n)) : Vec k m := fun i ↦ x (Fin.castAdd n i)
def lastPart (x : Vec k (m+n)) : Vec k n := fun i ↦ x (Fin.natAdd m i)

@[simp] theorem fstBlock (x : Vec k m) (y : Vec k n) : firstPart (Fin.append x y) = x :=
  funext (Fin.append_left x y)

@[simp] theorem sndBlock (x : Vec k m) (y : Vec k n) : lastPart (Fin.append x y) = y :=
  funext (Fin.append_right x y)

def rows (w : Vec k (4*n)) (i : Fin 4) : Vec k n :=
  fun j ↦ w (finProdFinEquiv (i,j))

def spaceOf (w : Vec k (4*n)) := Submodule.span k (Set.range (rows w))

theorem realize {V : Vec k m → Vec k (4*n)} (hV : Coords 1 V) {w : Vec k m}
    {x : Vec k n} (hx : x ∈ spaceOf (V w)) :
    ∃ b : Vec k m → Vec k n, Coords 1 b ∧ (∀ z, b z ∈ spaceOf (V z)) ∧ b w = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨fun z ↦ rows (V z) i, fun j ↦ hV _,fun z ↦ Submodule.subset_span ⟨i,rfl⟩,rfl⟩
  | zero => exact ⟨fun _ ↦ 0,fun _ ↦ Deg.const _,fun _ ↦ Submodule.zero_mem _,rfl⟩
  | add x y _ _ px py =>
    obtain ⟨b,hb,mb,rfl⟩ := px
    obtain ⟨u,hu,mu,rfl⟩ := py
    exact ⟨fun z ↦ b z + u z,fun i ↦ (hb i).add (hu i),
      fun z ↦ (spaceOf (V z)).add_mem (mb z) (mu z),rfl⟩
  | smul c x _ px =>
    obtain ⟨b,hb,mb,rfl⟩ := px
    exact ⟨fun z ↦ c • b z,fun i ↦ (hb i).left c,
      fun z ↦ (spaceOf (V z)).smul_mem c (mb z),rfl⟩

theorem removeMember [IsAlgClosed k] {F : Poly k n} (hom : F.IsHomogeneous 4)
    {P : Poly k (m+n)} (cap : P.totalDegree ≤ d)
    {V : Vec k m → Vec k (4*n)} (hV : Coords 1 V) {w : Vec k m} {x : Vec k n}
    (hx : x ∈ spaceOf (V w)) (on : eval x F = 0)
    (vis : visible (spaceOf (V w)) F) (hit : eval (Fin.append w x) P ≠ 0) :
    ∃ R : Poly k m, R.totalDegree ≤ blockBound d ∧ eval w R ≠ 0 ∧
      ∀ z, eval z R ≠ 0 → ∃ y ∈ spaceOf (V z), eval y F = 0 ∧ eval (Fin.append z y) P ≠ 0 := by
  obtain ⟨v,hv,out⟩ := vis
  obtain ⟨b,hb,mb,rfl⟩ := realize hV hx
  obtain ⟨u,hu,mu,rfl⟩ := realize hV hv
  obtain ⟨R,e,nz,t⟩ := removeBlock hom cap hb hu on out hit
  refine ⟨R,e,nz,?_⟩
  intro z hz
  obtain ⟨s,a,b'⟩ := t z hz
  exact ⟨_,(spaceOf (V z)).add_mem (mb z) ((spaceOf (V z)).smul_mem s (mu z)),a,b'⟩

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.quarticMarkedFrame : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] {n d : ℕ} {F : Poly k n}
    {P : Poly k (4*n+n+n)} {w : Vec k (4*n)} {x y : Vec k n},
    F.IsHomogeneous 4 → P.totalDegree ≤ d → visible (spaceOf w) F →
    x ∈ spaceOf w → y ∈ spaceOf w → eval x F = 0 → eval y F = 0 → eval (pack w x y) P ≠ 0 →
    ∃ R : Poly k (4*n), R.totalDegree ≤ blockBound (blockBound d) ∧ R ≠ 0 ∧
      ∀ z, eval z R ≠ 0 → ∃ u ∈ spaceOf z, ∃ v ∈ spaceOf z, eval u F = 0 ∧ eval v F = 0 ∧
        eval (pack z u v) P ≠ 0

theorem Result.quarticMarkedFrame : Claim.quarticMarkedFrame := by
  intro k _ _ n d F P w x y hom cap vis hx hy ox oy hit
  have pre : Coords 1 (firstPart (m:=4*n) (n:=n) (k:=k)) := fun _ ↦ Deg.coord _
  obtain ⟨A,da,ha,test⟩ := removeMember hom cap pre (w:=Fin.append w x) (by simpa) oy (by simpa) hit
  obtain ⟨B,db,hb,out⟩ := removeMember hom da Coords.self hx ox vis ha
  refine ⟨B,db,fun e ↦ hb (by rw [e,map_zero]),?_⟩
  intro z nz
  obtain ⟨u,hu,e,ok⟩ := out z nz
  obtain ⟨v,hv,f,t⟩ := test _ ok
  rw [fstBlock] at hv
  exact ⟨u,hu,v,hv,e,f,t⟩

end DimensionGrowth
