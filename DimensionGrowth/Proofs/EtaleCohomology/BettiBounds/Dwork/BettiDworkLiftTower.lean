/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkTorusOrthogonality
import Mathlib.Tactic

/-! The Teichmüller lifts of coefficients can be fixed over the base
field before choosing a finite extension over which to sum. -/
@[expose] public noncomputable section
namespace DimensionGrowth.BettiPhaseGraph

variable {k F : Type} [Field k] [Field F] [Fintype k] [Fintype F] [Algebra k F]
variable (p : ℕ) [Fact p.Prime] [CharP k p] [CharP F p]

omit [Fintype k] [CharP k p] [CharP F p] in
theorem dworkResidueEmbedding_extends (j : k →+* dworkResidue p) :
    ∃ J : F →+* dworkResidue p,∀ a : k,J (algebraMap k F a)=j a := by
  let : Algebra k (dworkResidue p) := j.toAlgebra
  let J := IsAlgClosed.lift (R:=k) (S:=F) (M:=dworkResidue p)
  exact ⟨J.toRingHom,J.commutes⟩

theorem dworkLiftValue_tower (j : k →+* dworkResidue p) (J : F →+* dworkResidue p)
    (ext : ∀ a : k,J (algebraMap k F a)=j a) (a : k) :
    dworkLiftValue p J (algebraMap k F a)=dworkLiftValue p j a := by
  let t := dworkTeichLift p j a
  have iterate (m : ℕ) : t^(Fintype.card k^m)=t := by
    induction m with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_mul,ih,dworkTeichLift_pow]
  have q : Fintype.card F=Fintype.card k^Module.finrank k F := Module.card_eq_pow_finrank
  have same : dworkTeichLift p J (algebraMap k F a)=t := by
    apply (dworkTeichLift_unique p J _).unique (dworkTeichLift_unique p J _).exists.choose_spec
    exact ⟨q ▸ iterate _,(dworkTeichLift_reduction p j a).trans (ext a).symm⟩
  exact congrArg Subtype.val same

end DimensionGrowth.BettiPhaseGraph
