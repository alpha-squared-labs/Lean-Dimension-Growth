/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicLowerShriekTower
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportTowerExcision

/-! The long exact sequence of the actual compact cohomology tower used
for arithmetic ranks. The same short exact coefficient sequences and their
connecting maps work for a bounded-below triangulated functor. -/
public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite CategoryTheory.LAdicTower
open AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false

variable (B : BigEtaleSite.{0}) (X : B.Scheme) (ℓ : ℕ)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property)
    (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian X.obj] [Fact ℓ.Prime]

variable (F : LAdicSheaf B X ℓ)
  (hF : ∀ n, PowExact ℓ (n + 1) (LAdicSheaf.etaleLevel B X ℓ F n))
  (Φ : DerivedCategory.Plus (EtaleModules.{0,0} ℤ_[ℓ] X.obj) ⥤ DerivedCategory.Plus (ModuleCat.{1} ℤ_[ℓ]))
  [Φ.CommShift ℤ] [Φ.IsTriangulated]

def latticeCompactLESData (q : ℤ) :
    LESData (LAdicSheaf.padicTower B X ℓ F ⋙ singleHomology Φ q)
      (LAdicSheaf.padicTower B X ℓ F ⋙ singleHomology Φ (q + 1)) ℓ where
  vT n := (singleHomology Φ q).map
    ((LAdicSheaf.padicTower_isStrict B X ℓ F).verschiebung n)
  vS n := (singleHomology Φ (q + 1)).map
    ((LAdicSheaf.padicTower_isStrict B X ℓ F).verschiebung n)
  hvT := (LAdicSheaf.padicTower_isStrict B X ℓ F).isVerschiebung.map _
  hvS := (LAdicSheaf.padicTower_isStrict B X ℓ F).isVerschiebung.map _
  δ a b := singleHomologyδ Φ
    (LAdicSheaf.levelSES_shortExact B X ℓ F hF a b) q (q + 1) rfl
  exactT a b m hm X' x hx := by
    subst hm
    obtain ⟨X'', π, hπ, y, hy⟩ := (singleHomology_exact₂ Φ
      (LAdicSheaf.levelSES_shortExact B X ℓ F hF a b) q).exact_up_to_refinements x hx
    exact ⟨X'', π, hπ, y, by
      rw [hy]
      exact congrArg (y ≫ ·) (map_verschiebungMap (singleHomology Φ q)
        (LAdicSheaf.padicTower B X ℓ F) (LAdicSheaf.padicTower_isStrict B X ℓ F).verschiebung
        (show a ≤ a + b + 1 by omega))⟩
  exactS a b m hm X' x hx := by
    subst hm
    obtain ⟨X'', π, hπ, y, hy⟩ := (singleHomology_exact₂ Φ
      (LAdicSheaf.levelSES_shortExact B X ℓ F hF a b) (q + 1)).exact_up_to_refinements x hx
    exact ⟨X'', π, hπ, y, by
      rw [hy]
      exact congrArg (y ≫ ·) (map_verschiebungMap (singleHomology Φ (q + 1))
        (LAdicSheaf.padicTower B X ℓ F) (LAdicSheaf.padicTower_isStrict B X ℓ F).verschiebung
        (show a ≤ a + b + 1 by omega))⟩
  towerMap_δ a b m hm := by
    subst hm
    exact singleHomology_map_comp_δ Φ
      (LAdicSheaf.levelSES_shortExact B X ℓ F hF a b) q (q + 1) rfl
  exactδ a b m hm X' x hx := by
    subst hm
    exact (singleHomology_exact₃ Φ
      (LAdicSheaf.levelSES_shortExact B X ℓ F hF a b) q (q + 1) rfl).exact_up_to_refinements x hx
  δ_verschiebungMap a b m hm := by
    subst hm
    rw [← map_verschiebungMap (singleHomology Φ (q + 1))
      (LAdicSheaf.padicTower B X ℓ F) (LAdicSheaf.padicTower_isStrict B X ℓ F).verschiebung]
    exact singleHomologyδ_comp_map Φ
      (LAdicSheaf.levelSES_shortExact B X ℓ F hF a b) q (q + 1) rfl
  δ_towerMap a b := by
    have h := singleHomologyδ_naturality Φ
      (LAdicSheaf.levelSESMap B X ℓ F a b) (LAdicSheaf.levelSES_shortExact B X ℓ F hF (a + 1) b)
      (LAdicSheaf.levelSES_shortExact B X ℓ F hF a b) q (q + 1) rfl
    dsimp [LAdicSheaf.levelSESMap] at h
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h.symm

end DimensionGrowth.BettiPhaseGraph
