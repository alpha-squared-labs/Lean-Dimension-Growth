/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ThroughPair
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}
variable [CharZero k] {a : Vec k n}
variable {w : Vec k (4*n)} {S : Submodule k (Vec k n)}

def pairCap := tangentBound 5 16 9 + 1 + 4

def pairData (F : Poly k n) :=
  ∃ P : Poly k (4*n+n+n), P.totalDegree ≤ pairCap ∧
    (∃ (w : Vec k (4*n)) (x y : Vec k n), visible (spaceOf w) F ∧
      x ∈ spaceOf w ∧ y ∈ spaceOf w ∧ eval x F = 0 ∧ eval y F = 0 ∧ eval (pack w x y) P ≠ 0) ∧
    ∀ (w : Vec k (4*n)) (x y : Vec k n), eval x F = 0 → commonConic F (spaceOf w) x y →
      eval (pack w x y) P = 0

abbrev W0 (t : Vec k (4*n+n+n)) : Vec k (4*n) := firstPart (m:=4*n) (n:=n) (firstPart (n:=n) t)
abbrev X0 (t : Vec k (4*n+n+n)) : Vec k n := lastPart (m:=4*n) (n:=n) (firstPart (n:=n) t)
abbrev Y0 (t : Vec k (4*n+n+n)) : Vec k n := lastPart (m:=4*n+n) (n:=n) t

theorem xCoord : Coords 1 (X0 (k:=k) (n:=n)) := Coords.self.fst.snd
theorem yCoord : Coords 1 (Y0 (k:=k) (n:=n)) := Coords.self.snd

theorem fromCurved [IsAlgClosed k] (size : 8 ≤ n) (irr : Irreducible F)
    (full : ∀ v, polar F v = 0 → v = 0) (c : Centre F x a) (hit : curved F x) : pairData F := by
  obtain ⟨w,y,hx,hy,on,dir,ok⟩ := conicWithFlag size c irr full hit
  let P (t : Vec k (4*n+n+n)) := five' F (X0 t) a
  let Y (t : Vec k (4*n+n+n)) := point' F (X0 t) a (Y0 t)
  have good : ready (P (pack w x y)) (Y (pack w x y)) (W0 (pack w x y)) := by
    simpa only [P,Y,W0,X0,Y0,pack,fstBlock,sndBlock]
  obtain ⟨A,da,nz,test⟩ := Result.sharpTangentExclusion
    (P:=P) (w:=W0) (y:=Y) (by decide : 2 ≤ 5) (by decide : 1 ≤ 9) Coords.self.fst.fst
    (pointDegree c.hom xCoord yCoord a) (fun z ↦ five'Hom c.hom _ _)
    (quinticDegree c.hom xCoord a) (pack w x y) good
  obtain ⟨B,db,e⟩ := (xCoord (n:=n)).dot a
  obtain ⟨D,dd,f⟩ := jetDegree c.hom xCoord yCoord
  refine ⟨A*B*D,(totalDegree_mul ..).trans (Nat.add_le_add
    ((totalDegree_mul ..).trans (Nat.add_le_add da db)) dd),
    ⟨w,x,y,visibleJ hx hy dir,hx,hy,c.on,on,?_⟩,?_⟩
  · simp only [map_mul,e,f,X0,Y0,pack,fstBlock,sndBlock,c.scale,mul_one]
    exact mul_ne_zero nz dir
  intro r u v z curve
  by_contra ne
  rw [map_mul,map_mul,e,f] at ne
  have keep := test _ (left_ne_zero_of_mul (left_ne_zero_of_mul ne))
  simp only [P,Y,W0,X0,Y0,pack,fstBlock,sndBlock] at ne keep
  exact keep (conicImage c.hom z (right_ne_zero_of_mul ne)
    (right_ne_zero_of_mul (left_ne_zero_of_mul ne)) curve).2

theorem pairExist [IsAlgClosed k] (size : 8 ≤ n) (hom : F.IsHomogeneous 4)
    (irr : Irreducible F) (full : ∀ v, polar F v = 0 → v = 0) : pairData F := by
  by_cases existsHit : ∃ x a, Centre F x a ∧ curved F x
  · obtain ⟨x,a,c,hit⟩ := existsHit
    exact fromCurved size irr full c hit
  obtain ⟨U,s⟩ := existsGeneral irr
  obtain ⟨x,on,sm⟩ := (s.on.and ((s.normals hom (by decide) irr full).nonzero (by omega))).exists
  have out : ¬F ∣ ell F x := by
    intro dvd
    have le := totalDegree_le_of_dvd_of_isDomain dvd (linNz sm)
    unfold ell at le
    rw [linDeg sm,hom.totalDegree irr.ne_zero] at le
    omega
  obtain ⟨y,zero,nz⟩ := (s.on.and (s.avoid out)).exists
  rw [evEll] at nz
  let w := encode ![x,y,0,0]
  have inside (i) : (![x,y,0,0] : Fin 4 → Vec k n) i ∈ spaceOf w := by
    apply Submodule.subset_span
    exact ⟨i,by simp [w]⟩
  have hx : x ∈ spaceOf w := inside 0
  have hy : y ∈ spaceOf w := inside 1
  obtain ⟨D,dd,f⟩ := jetDegree hom xCoord yCoord
  refine ⟨D,dd.trans (by decide),⟨w,x,y,visibleJ hx hy nz,hx,hy,on,zero,?_⟩,?_⟩
  · simpa only [f,X0,Y0,pack,fstBlock,sndBlock]
  intro z u v h curve
  simp only [f,X0,Y0,pack,fstBlock,sndBlock]
  by_contra ne
  obtain ⟨a,an⟩ := pairScale hom ne
  apply existsHit
  exact ⟨u,(a ⬝ᵥ u)⁻¹ • a,⟨hom,h,fun e ↦ ne (by rw [Jdot,e,zero_dotProduct]),by
    rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ an]⟩,(conicImage hom h ne an curve).1⟩

end DimensionGrowth.SharpTest

