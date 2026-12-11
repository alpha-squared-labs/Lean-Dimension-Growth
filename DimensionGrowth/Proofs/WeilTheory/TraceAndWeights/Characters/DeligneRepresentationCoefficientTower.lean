/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneLisseCoefficientTower
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationSheaf

/-! The arithmetic coefficient diagram of a continuous fundamental-group representation. -/

public noncomputable section
open Matrix AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] moduleCat_hasLimitsOfSize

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

variable [ConnectedSpace X.obj] (x : GeometricPoint X.obj) {r : ℕ}
  (ρ : EtaleFundamentalGroup X.obj x →* GL (Fin r) ℚ_[ℓ]) (hρ : Continuous ρ)

/-- The precise Stacks tower for a continuous rational representation in
the curve coinvariants theorem, with its integral model and transition maps,
is obtained by lifting a small coefficient diagram on the arithmetic site. -/
theorem representationPadicTower_descends :
    ∃ E : ℕᵒᵖ ⥤ Sheaf X.obj.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ]),
      Nonempty (E ⋙ sheafCompose _ (ModuleCat.uliftFunctor.{1,0} ℤ_[ℓ]) ≅
        LAdicSheaf.padicTower B X ℓ (LAdicSheaf.representationSheaf B X x ρ hρ)) :=
  lissePadicTower_descends B X ℓ _ (LAdicSheaf.representationSheaf_isLisse B X x ρ hρ)

end DimensionGrowth.Deligne
