/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.TangentFlag
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}
variable {w : Vec k (4*n)} {T : Submodule k (Vec k n)}

def lineCap := tangentBound 4 0 1

def lineWitness (F : Poly k n) (S : Submodule k (Vec k n)) :=
  ∃ P : Poly k n, P.totalDegree ≤ lineCap ∧
    (∃ y ∈ S, eval y F = 0 ∧ eval y P ≠ 0) ∧ ∀ z, containedLine F S z → eval z P = 0

theorem Coords.fst {V : Vec k m → Vec k (n+d)} {e : ℕ} (h : Coords e V) :
    Coords e (fun z ↦ firstPart (V z)) := fun _ ↦ h _

theorem Coords.snd {V : Vec k m → Vec k (n+d)} {e : ℕ} (h : Coords e V) :
    Coords e (fun z ↦ lastPart (V z)) := fun _ ↦ h _

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.quarticLineWitness : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ} {F : Poly k n},
    8 ≤ n → F.IsHomogeneous 4 → Irreducible F → (∀ v, polar F v = 0 → v = 0) →
    ∃ R : Poly k (4*n), R.totalDegree ≤ blockBound lineCap ∧ R ≠ 0 ∧
      ∀ w, eval w R ≠ 0 → lineWitness F (spaceOf w)

theorem Result.quarticLineWitness : Claim.quarticLineWitness := by
  intro k _ _ _ n F big hom irr full
  obtain ⟨U,s⟩ := existsGeneral irr
  obtain ⟨y,h⟩ := (sharpTangentPlane big (Or.inl rfl) hom irr full s).exists
  obtain ⟨u,dir⟩ := chooseDirection h.2.1
  obtain ⟨w,hw,hu,hit⟩ := h.frame dir
  have vis := visibleJ hw hu dir
  let V := firstPart (k:=k) (m:=4*n) (n:=n)
  let Y := lastPart (k:=k) (m:=4*n) (n:=n)
  have r : ready F (Y (Fin.append w y)) (V (Fin.append w y)) := by simpa [Y,V]
  obtain ⟨A,da,nz,b⟩ := sharpTangentExclusion (P:=fun _ ↦ F) (w:=V) (y:=Y) (d:=0)
    (by decide : 2 ≤ 4) (by decide : 1 ≤ 1) Coords.self.fst Coords.self.snd
    (fun _ ↦ hom) (fun _ ↦ Deg.const _) (Fin.append w y) r
  obtain ⟨R,dr,nr,test⟩ := removeMember hom da Coords.self hw h.1 vis nz
  refine ⟨R,dr,fun e ↦ nr (by rw [e,map_zero]),?_⟩
  intro z hz
  obtain ⟨v,hv,ev,ok⟩ := test z hz
  obtain ⟨B,dB,e⟩ := Deg.test da ((Coords.fixed z).append Coords.self)
  refine ⟨B,by simpa [lineCap] using dB,⟨v,hv,ev,by rwa [e]⟩,?_⟩
  intro t line
  rw [e]
  by_contra ne
  exact b (Fin.append z t) ne (by simpa only [V,Y,fstBlock,sndBlock])

end DimensionGrowth
