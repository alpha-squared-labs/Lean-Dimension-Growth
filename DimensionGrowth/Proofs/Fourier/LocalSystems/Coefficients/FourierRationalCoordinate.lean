/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhasePoles
public import Mathlib.FieldTheory.RatFunc.Valuation

/-! Using the phase itself as a transcendence coordinate gives a simple
pole at infinity before taking the finite projection of its component. -/

public noncomputable section
open scoped Classical WithZero IntermediateField
open Module Polynomial IntermediateField
namespace DimensionGrowth

/-- In any function field of degree prime to p over k(f), every
nonconstant affine linear function of the transcendental element f
defines an irreducible Artin–Schreier polynomial. Extra transcendence
coordinates of the component may be included in k. -/
theorem fourierPhase_transcendentalCoordinate {k F : Type*} [Field k] [Field F] [Algebra k F]
    {p : ℕ} [Fact p.Prime] [CharP k p] (f : F) (tr : Transcendental k f)
    (noDiv : ¬p ∣ finrank k⟮f⟯ F) {a : k} (ha : a≠0) (c : k) :
    Irreducible (X^p-X-C (algebraMap k F a*f+algebraMap k F c) : Polynomial F) := by
  let e := RatFunc.algEquivOfTranscendental f tr
  let v := RatFunc.inftyValuation k
  have pole : v.ord (RatFunc.X : RatFunc k) = -(1:ℤ) := by
    simp [v,Valuation.ord_def]
  have base := fourierPhase_smallPole_irreducible v pole (by decide) (Fact.out : p.Prime).one_lt ha c
  let u := algebraMap k k⟮f⟯ a * AdjoinSimple.gen k f + algebraMap k k⟮f⟯ c
  have rootFree (w : k⟮f⟯) : w^p-w ≠ u := by
    intro eq
    apply ((TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C_iff p).mp base) (e.symm w)
    simpa [e,u] using congrArg e.symm eq
  have : CharP k⟮f⟯ p := charP_of_injective_algebraMap (algebraMap k k⟮f⟯).injective p
  have over := fourierPhase_primeToDegree
    (TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C p rootFree) noDiv
  simpa [u] using over

end DimensionGrowth
