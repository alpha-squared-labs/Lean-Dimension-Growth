/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ChowFormula
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type} {n a r : ℕ}
variable {F P : Poly k 4} {e : Fin (r+1) ≃ ConicTestGrid}

def Incident (F P : Poly k 4) (e : Fin (r+1) ≃ ConicTestGrid)
    (u : Vec k (r+1)) (x : Vec k 4) :=
  eval x P ≠ 0 ∧ ∃ C : PlaneCurve k, x ∈ C.pts ∧
    (∀ z ∈ C.pts, eval z F = 0) ∧ ∃ c : k, c ≠ 0 ∧ u = c • C.grid e

def diagram (F P : Poly k 4) (e : Fin (r+1) ≃ ConicTestGrid) :=
  {z : Vec k ((r+1)+4) | Incident F P e (firstPart z) (lastPart z)}

@[simp] theorem diagram_append (u : Vec k (r+1)) (x : Vec k 4) :
    Fin.append u x ∈ diagram F P e ↔ Incident F P e u x := by simp [diagram]

theorem incident_iff (B : QuadChart k a) (u : Vec k (r+1)) (x : Vec k 4) :
    Incident F P e u x ↔ eval x P ≠ 0 ∧
      ∃ y q c, tested F e u x y (quadratic B q) c := by
  refine and_congr_right fun _ ↦ ⟨?_,?_⟩
  · rintro ⟨C,hx,on,c,nc,rfl⟩
    refine ⟨C.y,B.symm ⟨C.Q,C.hom⟩,fun _ ↦ c,?_⟩
    rw [quadratic,LinearEquiv.apply_symm_apply]
    exact ⟨C.nz,nc,hx,fun w hw ↦ ⟨on w hw,C.reg w hw.1 hw.2⟩,
      fun j ↦ congrArg (c * ·) (C.raw e j)⟩
  rintro ⟨y,q,c,nz,nc,hx,on,eq⟩
  let C : PlaneCurve k := ⟨y,quadratic B q,nz,qHom B q,fun w hy hq ↦ (on w ⟨hy,hq⟩).2⟩
  exact ⟨C,hx,fun w hw ↦ (on w hw).1,c 0,nc,_root_.funext fun j ↦
    (eq j).trans (congrArg (c 0 * ·) (C.raw e j).symm)⟩

theorem diagramFormula {H G : ι → Poly k 4} {d b : ℕ}
    (dh : ∀ i, (H i).totalDegree ≤ d) (dg : ∀ i, (G i).totalDegree ≤ b)
    (e : Fin (r+1) ≃ ConicTestGrid) :
    Uniform fun i z ↦ z ∈ diagram (H i) (G i) e := by
  obtain ⟨a,⟨B⟩⟩ := quadChart_exists k
  simp only [diagram,Set.mem_setOf_eq,incident_iff B]
  have s : Coords 1 (fun z : Vec k ((r+1)+4) ↦ (lastPart z : Vec k 4)) := Coords.self.snd
  refine (Uniform.zero (f:=fun i z ↦ eval (lastPart z) (G i)) (fun i ↦ Deg.test (dg i) s)).neg.both ?_
  apply Uniform.someVec
  apply Uniform.someVec
  apply Uniform.someVec
  exact testedUniform B dh e Coords.self.fst.snd Coords.self.fst.fst.snd
    Coords.self.fst.fst.fst.snd Coords.self.snd Coords.self.fst.fst.fst.fst

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpChowIncidence : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {r : ℕ}
    (e : Fin (r+1) ≃ ConicTestGrid) (d b : ℕ), ∃ c : ℕ,
    ∀ F P : Poly k 4, F.totalDegree ≤ d → P.totalDegree ≤ b → complexity (diagram F P e) c

theorem Result.sharpChowIncidence : Claim.sharpChowIncidence := by
  intro k _ _ _ r e d b
  let I := {v : Poly k 4 × Poly k 4 // v.1.totalDegree ≤ d ∧ v.2.totalDegree ≤ b}
  obtain ⟨c,h⟩ := diagramFormula (ι:=I) (H:=fun i ↦ i.val.1) (G:=fun i ↦ i.val.2)
    (d:=d) (b:=b) (fun i ↦ i.property.1) (fun i ↦ i.property.2) e
  exact ⟨c,fun F P df dp ↦ h ⟨(F,P),df,dp⟩⟩

end DimensionGrowth
