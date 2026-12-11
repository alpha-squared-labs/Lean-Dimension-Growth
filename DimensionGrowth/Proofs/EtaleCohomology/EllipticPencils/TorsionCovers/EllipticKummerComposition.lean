/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticKummerDegree
public import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! Composition of nonconstant rational Kummer coordinates over an arbitrary field. -/

@[expose] public noncomputable section
open Polynomial IntermediateField
open DimensionGrowth.EllipticKummerDegree (xDegree)
namespace DimensionGrowth.EllipticKummerComposition

variable {k : Type} [Field k]

theorem transcendental_of_degree_pos {s : RatFunc k} (hs : 0 < xDegree s) :
    Transcendental k s := by
  apply s.transcendental_of_ne_C
  rintro ⟨c,rfl⟩
  simp [xDegree] at hs

/-- Substitution of a nonconstant rational function for the variable. -/
def substitute (s : RatFunc k) (hs : 0 < xDegree s) : RatFunc k →ₐ[k] RatFunc k :=
  (k⟮s⟯).val.comp (RatFunc.algEquivOfTranscendental s (transcendental_of_degree_pos hs)).toAlgHom

theorem substitute_polynomial (s : RatFunc k) (hs : 0 < xDegree s) (p : k[X]) :
    substitute s hs (algebraMap k[X] (RatFunc k) p) = p.aeval s := by
  change (↑((RatFunc.algEquivOfTranscendental s (transcendental_of_degree_pos hs))
    (algebraMap k[X] (RatFunc k) p)) : RatFunc k) = _
  rw [RatFunc.algEquivOfTranscendental_algebraMap]
  exact ((k⟮s⟯).aeval_coe (AdjoinSimple.gen k s) p).symm

/-- The projective degree is multiplicative, with the same convention
of degree zero for a constant outer rational function. -/
theorem degree_substitute (s : RatFunc k) (hs : 0 < xDegree s) (r : RatFunc k) :
    xDegree (substitute s hs r) = xDegree r * xDegree s := by
  let σ := substitute s hs
  let E := k⟮r⟯
  let L := k⟮s⟯
  let M := E.map σ
  let e := RatFunc.algEquivOfTranscendental s (transcendental_of_degree_pos hs)
  have mapped : M = k⟮σ r⟯ := by simp [M,E,IntermediateField.adjoin_map]
  have inc : M ≤ L := by
    rintro _ ⟨x,_,rfl⟩
    exact (e x).property
  let : Algebra M L := (IntermediateField.inclusion inc).toAlgebra
  let : IsScalarTower M L (RatFunc k) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have rank : Module.finrank E (RatFunc k) = Module.finrank M L :=
    Algebra.finrank_eq_of_equiv_equiv (E.equivMap σ).toRingEquiv e.toRingEquiv
      (by ext; rfl)
  calc
    xDegree (σ r) = Module.finrank M (RatFunc k) := by
      rw [mapped]
      exact (σ r).finrank_eq_max_natDegree.symm
    _ = Module.finrank M L * Module.finrank L (RatFunc k) := (Module.finrank_mul_finrank ..).symm
    _ = xDegree r * xDegree s := by rw [←rank]; exact congrArg₂ (·*·) r.finrank_eq_max_natDegree s.finrank_eq_max_natDegree

end DimensionGrowth.EllipticKummerComposition
