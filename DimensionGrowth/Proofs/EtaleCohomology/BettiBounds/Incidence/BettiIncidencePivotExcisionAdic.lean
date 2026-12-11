/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidencePivotExcisionProjective

/-! Reverse mixed exchange for the finite layers of an adic sheaf from
punctured-line excision on the original projective pivots. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme MvPolynomial
open Stacks.ProjectiveCohomology Stacks.EtaleCohomology AlgebraicGeometry.SmallEtale Opposite

namespace DimensionGrowth.BettiIncidenceBaseChange

attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] (n : ℕ)
local notation "T" => MvPolynomial (Fin (n+1)) k
local notation "B" => Spec (.of T)
local notation "S" => AlgebraicGeometry.Proj (polyGrading k (n+1))

section Adic

variable (Q : BigEtaleSite.{0}) (Y : Q.Scheme) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (a : ℕ) (S₁ U₁ : Q.Scheme) (g : U₁ ⟶ S₁),
    ((AlgebraicGeometry.smallEtaleBaseChange Q g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (a + 1))))
      (SmallEtale.topology Q S₁.obj S₁.property) (SmallEtale.topology Q U₁.obj U₁.property)).IsRightAdjoint]
  [∀ (a : ℕ) (S₁ : Q.Scheme) (V : SmallEtale Q S₁.obj S₁.property),
    HasWeakSheafify ((SmallEtale.topology Q S₁.obj S₁.property).over V) (ModuleCat.{1} (ZMod (ℓ ^ (a + 1))))]
  [∀ a : ℕ, HasWeakSheafify (SmallEtale.topology Q Y.obj Y.property) (ModuleCat.{1} (ZMod (ℓ^(a+1))))]
  [IsNoetherian Y.obj]

/-- Every finite layer of an actual adic system has reverse exchange
over the same geometric generic parameter. The coefficient functor may be
the pullback to the geometric fiber followed by forgetting the scalar action. -/
def projectiveAdicGenericReverseExchangeIso_of_pivots (K : Type) [Field K] [Algebra (B).functionField K]
    [Algebra.IsSeparable (B).functionField K] {U Z : Scheme} (j : U ⟶ S) [IsOpenImmersion j]
    (i : Z ⟶ S) [IsClosedImmersion i] (ranges : Set.range j.base = (Set.range i.base)ᶜ)
    (L : LAdicSheaf Q Y ℓ)
    (G : Sheaf Y.obj.smallEtaleTopology (ModuleCat.{1} ℤ_[ℓ]) ⥤ Sheaf U.smallEtaleTopology Ab.{1})
    [G.Additive] (a : ℕ) (pivots : ProjectivePivotExcisionAt k n (ℓ ^ (a+1))) :=
  projectiveGenericReverseExchangeIso_of_pivots k n K (ℓ ^ (a+1)) pivots j i ranges
    (G.obj ((LAdicSheaf.padicTower Q Y ℓ L).obj (op a)))
    (by rw [← G.map_id, ← G.map_nsmul, Deligne.padicTower_level_annihilator, G.map_zero])

end Adic
end DimensionGrowth.BettiIncidenceBaseChange
