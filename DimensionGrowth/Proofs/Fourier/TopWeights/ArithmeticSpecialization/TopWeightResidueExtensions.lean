/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightRankOneGrid
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactFibreRealization
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.AffineLineOpenPointCount

/-! Extensions of prescribed degree above the field of definition of a
geometric parameter, with its coordinates kept in the fixed closure. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth
open Deligne
set_option autoImplicit false

/-- Every positive power of the residue Frobenius is realized by the original
parameter in a finite field in the chosen algebraic closure. -/
theorem topWeightExtension_of_residueDegree {k : Type} [Field k] [Fintype k] {p : ℕ}
    (z : Vec (Alg k) p) (m : ℕ) (hm : 0 < m) :
    ∃ (E : TopWeightExtension k) (x : Vec E.carrier p), extendVec E.embedding.toRingHom x = z ∧
      parameterExtensionDegree E.embedding x = m ∧ residueSize E.carrier = residueSize (parameterResidueField z)^m := by
  let F := parameterResidueField z
  let b := ringChar F
  have : CharP F b := ringChar.charP F
  have : Fact b.Prime := ⟨CharP.char_is_prime F b⟩
  obtain ⟨L,_,_,finite,degree⟩ := Stacks.EtaleCohomology.exists_finite_extension_finrank_eq (k:=F) b m hm
  let := Fintype.ofFinite L
  let : Algebra k L := ((algebraMap F L).comp (algebraMap k F)).toAlgebra
  let : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq' rfl
  let j : L →ₐ[F] Alg k := IsAlgClosed.lift
  let E : TopWeightExtension k := { carrier := L, embedding := j.restrictScalars k }
  let x := extendVec (algebraMap F L) (residueParameter z)
  have same : extendVec E.embedding.toRingHom x = z := funext fun s ↦ j.commutes (residueParameter z s)
  have sizes : Fintype.card L = Fintype.card F ^ m := by rw [Module.card_eq_pow_finrank (K:=F),degree]
  have power := parameterResidue_card_pow E.embedding x
  rw [same] at power
  refine ⟨E,x,same,?_,?_⟩
  · exact Nat.pow_right_injective (Fintype.one_lt_card (α:=F)) (power.trans sizes)
  · change (Fintype.card L : ℝ) = (Fintype.card F : ℝ)^m
    exact_mod_cast sizes

end DimensionGrowth
