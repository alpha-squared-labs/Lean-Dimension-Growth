/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChange
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneLisseFiniteLevels

/-! The smooth projections of the universal incidence give the base change
isomorphism for the actual finite levels of the integral coefficient tower,
after additive inverse image and forgetting scalars. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Opposite
open AlgebraicGeometry.SmallEtale

namespace DimensionGrowth.BettiIncidenceBaseChange

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X X₁ X₂ P P₁ P₂ : Scheme.{0}} (f : X ⟶ P) (f₁ : X₁ ⟶ P₁) (f₂ : X₂ ⟶ P₂)
  (b : P₁ ⟶ P) (i : P₂ ⟶ P₁) (v : X₁ ⟶ X) (v' : X₂ ⟶ X₁)
  (outer : IsPullback f₁ v b f) (inner : IsPullback f₂ v' i f₁)
  [Smooth b] [Smooth (i ≫ b)] [QuasiCompact f] [QuasiSeparated f]

include outer

/-- The finite-order condition used by smooth base change follows by mapping
the annihilating scalar of the identity through the geometric stalk. -/
theorem universalExchange_annihilated (F : Sheaf X.smallEtaleTopology Ab.{1}) (m : ℕ)
    (pos : 0 < m) (unit : IsUnit (m : Γ(P, ⊤))) (ann : m • 𝟙 F = 0) (q : ℕ) :
    IsIso ((higherBaseChangeMapAb i f₁ f₂ v' inner.w q).app ((smallEtalePullbackAb v).obj F)) := by
  apply universalExchange f f₁ f₂ b i v v' outer inner F _ q
  intro x a
  refine ⟨m, pos, by simpa only [Int.cast_natCast] using unit, ?_⟩
  let S := smallEtaleStalkAb x.hom
  have h : m • 𝟙 (S.obj F) = 0 := by
    rw [← S.map_id, ← S.map_nsmul, ann, S.map_zero]
  exact ConcreteCategory.congr_hom h a

variable (B : BigEtaleSite.{0}) (T : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (n : ℕ) (S U : B.Scheme) (g : U ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B U.obj U.property)).IsRightAdjoint]
  [∀ (n : ℕ) (S : B.Scheme) (V : SmallEtale B S.obj S.property),
    HasWeakSheafify ((SmallEtale.topology B S.obj S.property).over V) (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B T.obj T.property) (ModuleCat.{1} (ZMod (ℓ^(n+1))))]
  [IsNoetherian T.obj]

/-- All finite levels of an actual adic coefficient system satisfy the universal
exchange, including the lattices associated to the phase and signed phase. -/
theorem universalExchange_padicLevels (L : LAdicSheaf B T ℓ)
    (G : Sheaf T.obj.smallEtaleTopology (ModuleCat.{1} ℤ_[ℓ]) ⥤ Sheaf X.smallEtaleTopology Ab.{1})
    [G.Additive] (unit : IsUnit (ℓ : Γ(P, ⊤))) (n q : ℕ) :
    IsIso ((higherBaseChangeMapAb i f₁ f₂ v' inner.w q).app
      ((smallEtalePullbackAb v).obj (G.obj ((LAdicSheaf.padicTower B T ℓ L).obj (op n))))) := by
  apply universalExchange_annihilated f f₁ f₂ b i v v' outer inner _ (ℓ ^ (n + 1))
    (pow_pos (Fact.out : ℓ.Prime).pos _) (by simpa only [Nat.cast_pow] using unit.pow (n+1)) _ q
  rw [← G.map_id, ← G.map_nsmul, Deligne.padicTower_level_annihilator, G.map_zero]

end DimensionGrowth.BettiIncidenceBaseChange
