/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.LineRoots
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type} {n a r : ℕ}
variable {F P : Poly k 4} {e : Fin (r+1) ≃ ConicTestGrid}
variable {A : Poly k (4+4)} {G H : Poly k 4} {x y : Vec k 4}
variable {u v : Vec k 4}

theorem independentFromRoots (hom : F.IsHomogeneous 4) (nv : eval v F ≠ 0)
    {T : Finset k} (size : T.card = 4) (roots : ∀ t ∈ T, eval (u+t • v) F = 0) :
    LinearIndependent k ![u,v] := by
  have ne : v ≠ 0 := by
    rintro rfl
    exact nv (by simpa using hom.eval_smul 0 (0 : Vec k 4))
  refine linearIndependent_fin2.mpr ⟨ne,?_⟩
  change ∀ a : k, a • v ≠ u
  rintro a rfl
  have sub : T ⊆ {-a} := by
    intro t ht
    have h := roots t ht
    rw [←add_smul,hom.eval_smul] at h
    have z := (mul_eq_zero.mp h).resolve_right nv
    exact Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left
      (show t+a=0 from (add_comm ..).trans (eq_zero_of_pow_eq_zero z)))
  have := Finset.card_le_card sub
  simp [size] at this

theorem independentOnLine (ind : LinearIndependent k ![u,v]) (s : k) :
    u+s • v ≠ 0 ∧ u+s • v ∈ Submodule.span k ({u,v} : Set _) := by
  constructor
  · intro z
    exact (linearIndependent_fin2.mp ind).2 (-s) (by change (-s) • v = u; rw [neg_smul,eq_neg_of_add_eq_zero_left z])
  exact Submodule.add_mem _ (Submodule.subset_span (by simp))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpFourRoots : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {F G : Poly k 4} {A L : Poly k (4+4)}, F.IsHomogeneous 4 → Irreducible F →
    (∃ x, eval x F = 0 ∧ eval x G ≠ 0) →
    (∃ x y, eval x F = 0 ∧ eval y F = 0 ∧ eval (Fin.append x y) A ≠ 0) → L ≠ 0 →
    ∃ (u v : Vec k 4) (T : Finset k), eval (Fin.append u v) L ≠ 0 ∧
      LinearIndependent k ![u,v] ∧ T.card = 4 ∧
      (∀ t ∈ T, eval (u+t • v) F = 0 ∧ eval (u+t • v) G ≠ 0) ∧
      ∀ s ∈ T, ∀ t ∈ T, s ≠ t → eval (Fin.append (u+s • v) (u+t • v)) A ≠ 0

theorem Result.sharpFourRoots : Claim.sharpFourRoots := by
  intro k _ _ _ F G A L hom irr h g l
  obtain ⟨d,b⟩ := Result.sharpBadSecants hom irr h g
  obtain ⟨u,v,nz,nv,f,s⟩ := avoidLines l irr.ne_zero d b
  obtain ⟨T,card,r⟩ := rootsOfLine hom nv (fun t ht ↦ (simpleLine f t ht).2)
  exact ⟨u,v,T,nz,independentFromRoots hom nv card r,card,fun t ht ↦
    ⟨r t ht,(simpleLine f t (r t ht)).1⟩,fun x hx y hy ne ↦ separatedLine s ne (r x hx) (r y hy)⟩

end DimensionGrowth
