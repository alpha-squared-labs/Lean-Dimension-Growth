/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.PairObstruction
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}
variable [CharZero k] {a : Vec k n}
variable {w : Vec k (4*n)} {S : Submodule k (Vec k n)}

def conicWitness (F : Poly k n) (S : Submodule k (Vec k n)) :=
  ∃ P : Poly k (n+n), P.totalDegree ≤ pairCap ∧
    (∃ x ∈ S, ∃ y ∈ S, eval x F = 0 ∧ eval y F = 0 ∧ eval (Fin.append x y) P ≠ 0) ∧
    ∀ x y, eval x F = 0 → commonConic F S x y → eval (Fin.append x y) P = 0

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.quarticConicWitness : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ} {F : Poly k n},
    8 ≤ n → F.IsHomogeneous 4 → Irreducible F → (∀ v, polar F v = 0 → v = 0) →
    ∃ R : Poly k (4*n), R.totalDegree ≤ blockBound (blockBound pairCap) ∧ R ≠ 0 ∧
      ∀ w, eval w R ≠ 0 → conicWitness F (spaceOf w)

theorem Result.quarticConicWitness : Claim.quarticConicWitness := by
  intro k _ _ _ n F size hom irr full
  obtain ⟨A,cap,⟨w,x,y,vis,hx,hy,on,zero,nz⟩,test⟩ := pairExist size hom irr full
  obtain ⟨R,dr,nr,h⟩ := quarticMarkedFrame hom cap vis hx hy on zero nz
  refine ⟨R,dr,nr,?_⟩
  intro z hit
  have b : Coords 1 (fun t : Vec k (n+n) ↦
      pack z (firstPart (n:=n) t) (lastPart (m:=n) t)) :=
    ((Coords.fixed z).append Coords.self.fst).append Coords.self.snd
  obtain ⟨P,dp,e⟩ := Deg.test cap b
  obtain ⟨u,hu,v,hv,ou,ov,ok⟩ := h z hit
  refine ⟨P,by simpa only [mul_one] using dp,⟨u,hu,v,hv,ou,ov,?_⟩,?_⟩
  · simpa only [e,fstBlock,sndBlock]
  intro a c ha curve
  simpa only [e,fstBlock,sndBlock] using test z a c ha curve

end DimensionGrowth
