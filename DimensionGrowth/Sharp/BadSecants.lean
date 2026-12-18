/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.BadFibre
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type} {n a r : ℕ}
variable {F P : Poly k 4} {e : Fin (r+1) ≃ ConicTestGrid}
variable {A : Poly k (4+4)} {G H : Poly k 4} {x y : Vec k 4}

def badTangent (F G : Poly k 4) :=
  {z : Vec k (4+4) | eval (lastPart z) F = 0 ∧
    eval (lastPart z) G * J F (lastPart z) (firstPart z) = 0}

theorem tangentAnchor (hom : F.IsHomogeneous 4) (irr : Irreducible F)
    (hx : eval x F = 0) (hit : eval x G ≠ 0) :
    ∃ z v, eval z F = 0 ∧ eval z G * J F z v ≠ 0 := by
  have some : ∃ v, eval v F ≠ 0 := by
    by_contra! all
    exact irr.ne_zero (MvPolynomial.funext fun z ↦ (all z).trans (map_zero _).symm)
  obtain ⟨v,nz⟩ := some
  have d : polar F v ≠ 0 := by
    have h := eulerJ hom v
    intro eq
    exact mul_ne_zero (by norm_num : (↑(4:ℕ) : k) ≠ 0) nz (h.symm.trans (by rw [J,eq,map_zero]))
  have g : ¬ F ∣ G := by
    rintro ⟨Q,rfl⟩
    exact hit (by rw [map_mul,hx,zero_mul])
  obtain ⟨U,b⟩ := existsGeneral irr
  obtain ⟨z,on,ng,ne⟩ := (b.on.and ((b.avoid g).and (b.avoid (properPolar hom (by decide) irr d)))).exists
  exact ⟨z,v,on,mul_ne_zero ng ne⟩

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpBadSecants : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {F G : Poly k 4} {A : Poly k (4+4)}, F.IsHomogeneous 4 → Irreducible F →
    (∃ x, eval x F = 0 ∧ eval x G ≠ 0) →
    (∃ x y, eval x F = 0 ∧ eval y F = 0 ∧ eval (Fin.append x y) A ≠ 0) →
    dimAtMost (badTangent F G) (6:ℕ) ∧ dimAtMost (forbidden F F A) (5:ℕ)

theorem Result.sharpBadSecants : Claim.sharpBadSecants := by
  rintro k _ _ _ F G A hom irr ⟨x,on,hit⟩ ⟨s,t,hs,ht,ha⟩
  refine ⟨?_,forbiddenDim (s:=2) irr (hypersurface_dimAtMost irr.ne_zero)
    (fun _ _ ↦ properBound irr) hs ht ha⟩
  have a : Coords 1 (fun z : Vec k (4+4) ↦ (firstPart z : Vec k 4)) := Coords.self.fst
  have b : Coords 1 (fun z : Vec k (4+4) ↦ (lastPart z : Vec k 4)) := Coords.self.snd
  have j := movingJ (P:=fun _ : Vec k (4+4) ↦ F) (fun _ ↦ hom.totalDegree_le)
    (d:=0) (fun v ↦ Deg.const _) a b
  obtain ⟨B,_,e⟩ := (Deg.test (le_refl G.totalDegree) a).mul j
  have eq : badTangent F G = forbidden F 0 B := by
    ext z
    simp [badTangent,forbidden,e]
  rw [eq]
  obtain ⟨z,v,hz,nz⟩ := tangentAnchor hom irr on hit
  refine forbiddenDim (s:=3) irr ?_ ?_ hz (map_zero (eval v)) (by simpa [e] using nz)
  · simp only [map_zero,Set.setOf_true]
    exact Or.inr ⟨4,affineDim_univ _,le_rfl⟩
  intro Q w _ ne
  have nq : Q ≠ 0 := by rintro rfl; simp at ne
  exact dimAtMost_subset (fun _ h ↦ h.2) (hypersurface_dimAtMost nq)

end DimensionGrowth
