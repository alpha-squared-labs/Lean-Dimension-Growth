/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.BadSecants
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type} {n a r : ℕ}
variable {F P : Poly k 4} {e : Fin (r+1) ≃ ConicTestGrid}
variable {A : Poly k (4+4)} {G H : Poly k 4} {x y : Vec k 4}

def parametrized {l m : ℕ} (S : Set (Vec k n)) (f : Vec k (n+l) → Vec k m) :=
  {w | ∃ z ∈ S, ∃ t : Vec k l, f (Fin.append z t) = w}

theorem imageBound {l m d b : ℕ} {S : Set (Vec k n)} {f : Vec k (n+l) → Vec k m}
    (h : dimAtMost S d) (g : Coords b f) :
    dimAtMost (parametrized S f) (d+l : ℕ) := by
  choose Q cap val using g
  have eq : parametrized S f = parametrizedImage S Q := by
    simp only [parametrized,parametrizedImage,val]
  rw [eq]
  apply dimAtMost_of_affineDim_le
  rw [Nat.cast_add]
  exact (parametrizedImage_dimension S Q).trans (add_le_add_left (affineDim_le_of_dimAtMost h) _)

def markedLine (z : Vec k ((4+4)+1)) : Vec k (4+4) :=
  let y : Vec k 4 := firstPart (firstPart z : Vec k (4+4))
  let x : Vec k 4 := lastPart (firstPart z : Vec k (4+4))
  Fin.append (x - (lastPart z : Vec k 1) 0 • y) y

def joiningLine (z : Vec k ((4+4)+2)) : Vec k (4+4) :=
  let y : Vec k 4 := firstPart (firstPart z : Vec k (4+4))
  let x : Vec k 4 := lastPart (firstPart z : Vec k (4+4))
  let t : Vec k 2 := lastPart z
  Fin.append (x + t 0 • (y-x)) (t 1 • (y-x))

theorem markedLinePoly : Coords 2 (markedLine (k:=k)) := by
  have z : Coords 1 (fun z : Vec k ((4+4)+1) ↦ (firstPart z : Vec k (4+4))) := Coords.self.fst
  have t : Coords 1 (fun z : Vec k ((4+4)+1) ↦ (lastPart z : Vec k 1)) := Coords.self.snd
  exact ((z.snd.up (by decide)).sub (z.fst.scale (t 0))).append (z.fst.up (by decide))

theorem joiningLinePoly : Coords 2 (joiningLine (k:=k)) := by
  have z : Coords 1 (fun z : Vec k ((4+4)+2) ↦ (firstPart z : Vec k (4+4))) := Coords.self.fst
  have t : Coords 1 (fun z : Vec k ((4+4)+2) ↦ (lastPart z : Vec k 2)) := Coords.self.snd
  have dif : Coords 1 (fun u : Vec k ((4+4)+2) ↦
      (firstPart (firstPart u : Vec k (4+4)) : Vec k 4) - lastPart (firstPart u : Vec k (4+4))) :=
    z.fst.sub z.snd
  exact ((z.snd.up (by decide)).add (dif.scale (t 0))).append (dif.scale (t 1))

theorem avoidLines {L : Poly k (4+4)} (nz : L ≠ 0) (nf : F ≠ 0)
    (first : dimAtMost (badTangent F G) (6:ℕ)) (second : dimAtMost (forbidden F F A) (5:ℕ)) :
    ∃ u v : Vec k 4, eval (Fin.append u v) L ≠ 0 ∧ eval v F ≠ 0 ∧
      Fin.append u v ∉ parametrized (badTangent F G) markedLine ∧
      Fin.append u v ∉ parametrized (forbidden F F A) joiningLine := by
  have tail : Coords 1 (fun z : Vec k (4+4) ↦ (lastPart z : Vec k 4)) := Coords.self.snd
  obtain ⟨Q,_,ev⟩ := Deg.test (le_refl F.totalDegree) tail
  have nq : Q ≠ 0 := by
    rintro rfl
    apply nf
    apply MvPolynomial.funext
    intro z
    simpa using (ev (Fin.append (0 : Vec k 4) z)).symm
  have small := dimAtMost_union (d:=7) (hypersurface_dimAtMost nz)
    (dimAtMost_union (hypersurface_dimAtMost nq)
      (dimAtMost_union (imageBound first markedLinePoly) (imageBound second joiningLinePoly)))
  by_contra! bad
  have le := affineDim_le_of_dimAtMost (d:=7) (dimAtMost_subset (S:=Set.univ) (by
    intro z _
    have ex : ∃ u v : Vec k 4, Fin.append u v = z := by
      refine ⟨firstPart (n:=4) (m:=4) z,lastPart (n:=4) (m:=4) z,?_⟩
      change Vec k (4+4) at z
      apply _root_.funext
      intro i
      refine Fin.addCases (m:=4) (n:=4) ?_ ?_ i
      · intro j; rw [Fin.append_left]; rfl
      · intro j; rw [Fin.append_right]; rfl
    obtain ⟨u,v,rfl⟩ := ex
    by_cases h : eval (Fin.append u v) L = 0
    · exact Or.inl h
    by_cases h' : eval v F = 0
    · exact Or.inr (Or.inl (show eval (Fin.append u v) Q = 0 by simpa [ev]))
    exact Or.inr (Or.inr (or_iff_not_imp_left.mpr (bad u v h h')))) small)
  rw [affineDim_univ] at le
  norm_num at le

end DimensionGrowth.SharpTest

