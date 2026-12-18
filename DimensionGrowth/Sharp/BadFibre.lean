/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ChowSweep
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type} {n a r : ℕ}
variable {F P : Poly k 4} {e : Fin (r+1) ≃ ConicTestGrid}
variable {A : Poly k (4+4)} {G H : Poly k 4} {x y : Vec k 4}

theorem properBound (irr : Irreducible F) (on : eval x F = 0) (ne : eval x G ≠ 0) :
    dimAtMost {z | eval z F = 0 ∧ eval z G = 0} (2:ℕ) := by
  by_cases h : {z | eval z F = 0 ∧ eval z G = 0} = ∅
  · exact Or.inl h
  have out : ¬F ∣ G := by
    rintro ⟨Q,rfl⟩
    exact ne (by rw [map_mul,on,zero_mul])
  obtain ⟨d,eq,le⟩ := properIntersection_dimension F G irr out _ (Set.nonempty_iff_ne_empty.mpr h)
    (fun _ hz ↦ hz.1) (fun _ hz ↦ hz.2)
  exact Or.inr ⟨d,eq,by omega⟩

def forbidden (F H : Poly k 4) (A : Poly k (4+4)) :=
  {z : Vec k (4+4) | eval (lastPart z) F = 0 ∧ eval (firstPart z) H = 0 ∧
    eval (Fin.append (lastPart z) (firstPart z)) A = 0}

theorem forbiddenFormula (F H : Poly k 4) (A : Poly k (4+4)) :
    Uniform fun (_ : Unit) z ↦ z ∈ forbidden F H A := by
  have c : Coords 1 (fun z : Vec k (4+4) ↦ (firstPart z : Vec k 4)) := Coords.self.fst
  have d : Coords 1 (fun z : Vec k (4+4) ↦ (lastPart z : Vec k 4)) := Coords.self.snd
  exact (Uniform.fixed (Deg.test (le_refl F.totalDegree) d)).both
    ((Uniform.fixed (Deg.test (le_refl H.totalDegree) c)).both
      (Uniform.fixed (Deg.test (le_refl A.totalDegree) (d.append c))))

theorem forbiddenDim {s : ℕ} (irr : Irreducible F)
    (dim : dimAtMost {v | eval v H = 0} (s+1:ℕ))
    (cuts : ∀ (Q : Poly k 4) (v : Vec k 4), eval v H = 0 → eval v Q ≠ 0 →
      dimAtMost {w | eval w H = 0 ∧ eval w Q = 0} s)
    (hx : eval x F = 0) (hy : eval y H = 0) (hit : eval (Fin.append x y) A ≠ 0) :
    dimAtMost (forbidden F H A) (3+s:ℕ) := by
  obtain ⟨B,_,val⟩ := Deg.test (le_refl A.totalDegree) (Coords.self.append (Coords.fixed y))
  let Z := forbidden F H A
  let T := {z : Vec k (4+4) | eval (lastPart z) B = 0}
  have t : Uniform fun (_ : Unit) z ↦ z ∈ T :=
    Uniform.fixed (Deg.test (le_refl B.totalDegree) Coords.self.snd)
  obtain ⟨b,cb⟩ := (forbiddenFormula F H A).both t
  obtain ⟨c,cc⟩ := (forbiddenFormula F H A).both t.neg
  have a : dimAtMost (Z ∩ T) (3+s:ℕ) := by
    rw [show 3+s = 2+(s+1) by omega]
    refine incidence_dimension_over_tail _ ⟨b,cb ()⟩ _
      (properBound irr hx (show eval x B ≠ 0 by rwa [val])) (fun _ h ↦ ⟨h.1.1,h.2⟩) ?_
    intro z
    refine dimAtMost_subset ?_ dim
    intro v h
    simpa using h.1.2.1
  have g : dimAtMost (Z \ T) (3+s:ℕ) := by
    refine incidence_dimension_over_tail _ ⟨c,cc ()⟩ _ (hypersurface_dimAtMost (d:=3) irr.ne_zero)
      (fun _ h ↦ h.1.1) ?_
    intro z
    by_cases zero : eval z B = 0
    · exact Or.inl (by ext v; simp [T,zero])
    obtain ⟨Q,_,ev⟩ := Deg.test (le_refl A.totalDegree) ((Coords.fixed z).append Coords.self)
    refine dimAtMost_subset ?_ (cuts Q y hy (by rwa [ev,←val]))
    intro w h
    simp only [Set.mem_ofPred_eq,ev]
    simpa using h.1.2
  exact dimAtMost_subset (fun z hz ↦ (em (z ∈ T)).imp (fun h ↦ ⟨hz,h⟩) (fun h ↦ ⟨hz,h⟩))
    (dimAtMost_union a g)

end DimensionGrowth.SharpTest

