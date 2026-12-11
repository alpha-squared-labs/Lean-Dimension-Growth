/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSmallLisseLevels
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricDegreeZero
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.SmallEtaleSitePresentation

/-! Local constancy and vanishing of geometric compact sections of the small
coefficient diagram of an actual lisse ℓ-adic sheaf. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Opposite
open Stacks.EtaleCohomology Stacks.Frobenius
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


variable (F : LAdicSheaf B X ℓ)
  (S : ℕᵒᵖ ⥤ Sheaf X.obj.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ]))
  (e : S ⋙ sheafCompose X.obj.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} ℤ_[ℓ]) ≅
    LAdicSheaf.padicTower B X ℓ F)

include e in
/-- The actual small model at every precision is locally constant with
finitely generated integral stalk modules. -/
theorem lisseSmallPadicLevel_finiteLisse (hF : F.IsLisse) (i : ℕᵒᵖ) :
    (S.obj i).IsLocallyConstantIn _ (ModuleCat.isFG ℤ_[ℓ]) := by
  apply smallModule_finiteLisse_of_lift _ _ _ _ (e.app i)
  apply (isFiniteTypeLocallyConstant_sheafEquiv_functor_iff B X ℤ_[ℓ] _).mpr
  exact lissePadicLevel_finiteTypeLocallyConstant B X ℓ F hF i.unop

include e in
/-- Every small model of the lisse tower has locally constant module coefficients at each level. -/
theorem lisseSmallPadicLevel_locallyConstant (hF : F.IsLisse) (i : ℕᵒᵖ) :
    (S.obj i).IsLocallyConstantIn _ ⊤ :=
  (lisseSmallPadicLevel_finiteLisse B X ℓ F S e hF i).mono (fun _ _ ↦ trivial)

variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]
  (f : X.obj ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f))

include e in
/-- A lisse tower on a preirreducible nonproper geometric fibre has zero rational H⁰_c
for every chosen arithmetic compactification. -/
theorem lisseSmallGeometricCompactDegreeZero
    [QuasiCompact j.immersion] [PreirreducibleSpace (pullback f (specAlgebraMap k Ω) : Scheme.{0})]
    (nf : ¬ IsProper (pullback.snd f (specAlgebraMap k Ω))) (hF : F.IsLisse) :
    Subsingleton (smallGeometricCompactRational Ω f j ℓ 0 S) :=
  smallGeometricCompactDegreeZero_of_locallyConstant Ω f j nf ℓ S fun i ↦
    ⟨⊤, lisseSmallPadicLevel_locallyConstant B X ℓ F S e hF i⟩

end DimensionGrowth.Deligne
