/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PadicTowerExactSequences
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.HomologySequence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTowerSystem
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTowerWeights
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicCoefficientExtension

/-!
# The towers `n ↦ R^q f_! Fₙ` of an ℓ-adic sheaf with flat levels

Let `F` be an ℓ-adic sheaf on `X` and `f : X ⟶ Y` a morphism of the big étale site with a
compactification `j`. The levels of `F`, read as sheaves of `ℤ_ℓ`-modules on Mathlib's small
étale site, form a strict ℓ-adic tower (`Stacks.EtaleCohomology.LAdicSheaf.padicTower_isStrict`):
level `n` is killed by `ℓⁿ⁺¹` and the transitions are the quotients by `ℓⁿ⁺¹`. When the levels
of `F` are flat the sequences `0 → F_a → F_{a+b+1} → F_b → 0` are exact, and the long exact
sequences of `R^q f_!` (`Stacks.EtaleCohomology.singleHomology_exact₂` and its companions) on
them assemble into the data `CategoryTheory.LAdicTower.LESData` for the towers
`n ↦ R^q f_! Fₙ` and `n ↦ R^{q+1} f_! Fₙ`
(`Stacks.EtaleCohomology.LAdicSheaf.lowerShriekLESData`).

## Main results

* `Stacks.EtaleCohomology.LAdicSheaf.padicTower_isStrict`.
* `Stacks.EtaleCohomology.LAdicSheaf.powExact_padicTower`.
* `Stacks.EtaleCohomology.LAdicSheaf.lowerShriekLESData`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.LAdicTower CategoryTheory.Abelian
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SmallEtale

universe u

namespace Stacks.EtaleCohomology

attribute [local instance] moduleCat_hasLimitsOfSize

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian X.obj] [Fact ℓ.Prime]

/-! ### The exact sequences of `R^q f_!` on the levels -/

section LowerShriek

attribute [local instance] HasDerivedCategory.standard

variable {Y : Scheme.{u}} (f : X.obj ⟶
    Y) (j : CompactificationOf (Over.mk f)) (F : LAdicSheaf B X ℓ)
  (hF : ∀ n, PowExact ℓ (n + 1) (LAdicSheaf.etaleLevel B X ℓ F n))

/-- The morphism `0 → F_{a+1} → F_{a+b+2} → F_b → 0` ⟶ `0 → F_a → F_{a+b+1} → F_b → 0` given by
the transitions. -/
def LAdicSheaf.levelSESMap (a b : ℕ) :
    LAdicSheaf.levelSES B X ℓ F (a + 1) b ⟶ LAdicSheaf.levelSES B X ℓ F a b where
  τ₁ := towerMap (LAdicSheaf.padicTower B X ℓ F) (Nat.le_succ a)
  τ₂ := towerMap (LAdicSheaf.padicTower B X ℓ F) (show a + b + 1 ≤ a + 1 + b + 1 by omega)
  τ₃ := 𝟙 _
  comm₁₂ := (LAdicSheaf.padicTower_isStrict B X ℓ F).isVerschiebung.towerMap_verschiebungMap
    (Nat.le_succ a) (show a + b + 1 ≤ a + 1 + b + 1 by omega) (show a ≤ a + b + 1 by omega)
    (show a + 1 ≤ a + 1 + b + 1 by omega) (by omega)
  comm₂₃ := by
    dsimp
    rw [Category.comp_id, towerMap_comp]

/-- **The exact sequences of `R^q f_!` and `R^{q+1} f_!` on the levels of a flat ℓ-adic sheaf**,
as data `CategoryTheory.LAdicTower.LESData` for the towers `n ↦ R^q f_! Fₙ` and
`n ↦ R^{q+1} f_! Fₙ`. -/
def LAdicSheaf.lowerShriekLESData (q : ℤ) :
    LESData (LAdicSheaf.padicTower B X ℓ F ⋙ lowerShriekHomology ℤ_[ℓ] f j q)
      (LAdicSheaf.padicTower B X ℓ F ⋙ lowerShriekHomology ℤ_[ℓ] f j (q + 1)) ℓ where
  vT n := (lowerShriekHomology ℤ_[ℓ] f j q).map
    ((LAdicSheaf.padicTower_isStrict B X ℓ F).verschiebung n)
  vS n := (lowerShriekHomology ℤ_[ℓ] f j (q + 1)).map
    ((LAdicSheaf.padicTower_isStrict B X ℓ F).verschiebung n)
  hvT := (LAdicSheaf.padicTower_isStrict B X ℓ F).isVerschiebung.map _
  hvS := (LAdicSheaf.padicTower_isStrict B X ℓ F).isVerschiebung.map _
  δ a b := singleHomologyδ (derivedLowerShriek.{u, 0} f j ℤ_[ℓ])
    (LAdicSheaf.levelSES_shortExact B X ℓ F hF a b) q (q + 1) rfl
  exactT a b m hm X' x hx := by
    subst hm
    obtain ⟨X'', π, hπ, y, hy⟩ := (singleHomology_exact₂ (derivedLowerShriek.{u, 0} f j ℤ_[ℓ])
      (LAdicSheaf.levelSES_shortExact B X ℓ F hF a b) q).exact_up_to_refinements x hx
    exact ⟨X'', π, hπ, y, by
      rw [hy]
      exact congrArg (y ≫ ·) (map_verschiebungMap (lowerShriekHomology ℤ_[ℓ] f j q)
        (LAdicSheaf.padicTower B X ℓ F) (LAdicSheaf.padicTower_isStrict B X ℓ F).verschiebung
        (show a ≤ a + b + 1 by omega))⟩
  exactS a b m hm X' x hx := by
    subst hm
    obtain ⟨X'', π, hπ, y, hy⟩ := (singleHomology_exact₂ (derivedLowerShriek.{u, 0} f j ℤ_[ℓ])
      (LAdicSheaf.levelSES_shortExact B X ℓ F hF a b) (q + 1)).exact_up_to_refinements x hx
    exact ⟨X'', π, hπ, y, by
      rw [hy]
      exact congrArg (y ≫ ·) (map_verschiebungMap (lowerShriekHomology ℤ_[ℓ] f j (q + 1))
        (LAdicSheaf.padicTower B X ℓ F) (LAdicSheaf.padicTower_isStrict B X ℓ F).verschiebung
        (show a ≤ a + b + 1 by omega))⟩
  towerMap_δ a b m hm := by
    subst hm
    exact singleHomology_map_comp_δ (derivedLowerShriek.{u, 0} f j ℤ_[ℓ])
      (LAdicSheaf.levelSES_shortExact B X ℓ F hF a b) q (q + 1) rfl
  exactδ a b m hm X' x hx := by
    subst hm
    exact (singleHomology_exact₃ (derivedLowerShriek.{u, 0} f j ℤ_[ℓ])
      (LAdicSheaf.levelSES_shortExact B X ℓ F hF a b) q (q + 1) rfl).exact_up_to_refinements x hx
  δ_verschiebungMap a b m hm := by
    subst hm
    rw [← map_verschiebungMap (lowerShriekHomology ℤ_[ℓ] f j (q + 1))
      (LAdicSheaf.padicTower B X ℓ F) (LAdicSheaf.padicTower_isStrict B X ℓ F).verschiebung]
    exact singleHomologyδ_comp_map (derivedLowerShriek.{u, 0} f j ℤ_[ℓ])
      (LAdicSheaf.levelSES_shortExact B X ℓ F hF a b) q (q + 1) rfl
  δ_towerMap a b := by
    have h := singleHomologyδ_naturality (derivedLowerShriek.{u, 0} f j ℤ_[ℓ])
      (LAdicSheaf.levelSESMap B X ℓ F a b) (LAdicSheaf.levelSES_shortExact B X ℓ F hF (a + 1) b)
      (LAdicSheaf.levelSES_shortExact B X ℓ F hF a b) q (q + 1) rfl
    dsimp [LAdicSheaf.levelSESMap] at h
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h.symm

end LowerShriek

end Stacks.EtaleCohomology
