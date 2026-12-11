/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricDerivedTower
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneRepresentationCoefficientTower
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTowerWeights

/-! Integral geometric compact cohomology on the small arithmetic model of a lisse tower. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Opposite
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open EtaleCompactSections EtaleSiteComparison
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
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

variable {k : Type} [Field k] [Fintype k] (Ω : Type) [Field Ω] [Algebra k Ω]
  (f : X.obj ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f)) (n : ℕ)
local notation "πk" => fieldBaseChangeProj (Over.mk j.toBase) Ω
local notation "Jk" => (fieldBaseChange (Over.mk j.toBase) Ω).smallEtaleTopology
local notation "A" => AddCommGrpCat.{0}
local notation "U" => forget₂ (ModuleCat.{1} ℤ_[ℓ]) AddCommGrpCat.{1}
local notation "L" => AddCommGrpCat.uliftFunctor.{1,0}
local notation "H" => extensionByZero j.immersion ℤ_[ℓ] ⋙ sheafCompose j.space.smallEtaleTopology
  (forget₂ (ModuleCat.{0} ℤ_[ℓ]) (A)) ⋙ arithmeticPullback (πk) (A) ⋙ Sheaf.functorH.{0,0} (Jk) n

variable (F : LAdicSheaf B X ℓ) (S : ℕᵒᵖ ⥤ Sheaf X.obj.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ]))
  (e : S ⋙ sheafCompose X.obj.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} ℤ_[ℓ]) ≅
    LAdicSheaf.padicTower B X ℓ F)

/-- The limit of the original small compact groups of a model of the finite levels
is isomorphic to the additive group of the Stacks integral geometric compact cohomology. -/
def lisseGeometricCompactLimit :
    (L).obj (limit (S ⋙ (H))) ≅ (U).obj
      (LAdicSheaf.geometricCompactlySupportedCohomology B X ℓ f j Ω F n) :=
  geometricCompactDerivedLimit ℤ_[ℓ] Ω f j n S _ e ≪≫
    (U).mapIso (lim.mapIso (LAdicSheaf.padicTowerCohomologyIso B X ℓ f j Ω F n))

variable (p q : ℕ) [Fact p.Prime] [CharP k p] [CharP Ω p]
  (hcard : Fintype.card k = p ^ q) (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ x, σ x = x ^ Fintype.card k)
local notation "sk" => IsPullback.of_hasPullback j.toBase (specAlgebraMap k Ω)
local notation "C" => extensionByZero j.immersion ℤ_[ℓ] ⋙ sheafCompose j.space.smallEtaleTopology
  (forget₂ (ModuleCat.{0} ℤ_[ℓ]) (A))
local notation "δ" => Functor.whiskerLeft (C) (deckCohomology (πk) (baseChangedConstantIso (sk) σ.symm)
  (baseChangedConstantIso_projection (sk) σ.symm) n)

include hσ in
/-- The original deck action on the integral groups is the canonical geometric
Frobenius on the compact cohomology of the ℓ-adic sheaf. -/
theorem lisseGeometricCompactLimit_frobenius :
    (L).map (lim.map (Functor.whiskerLeft S (δ))) ≫ (lisseGeometricCompactLimit B X ℓ Ω f j n F S e).hom =
      (lisseGeometricCompactLimit B X ℓ Ω f j n F S e).hom ≫
        (U).map (LAdicSheaf.geometricCompactlySupportedFrobenius B X ℓ f j Ω p q hcard F n) := by
  let T := LAdicSheaf.padicTower B X ℓ F
  let c := LAdicSheaf.padicTowerCohomologyIso B X ℓ f j Ω F n
  let a := Functor.whiskerLeft T (compactSupportSheafFrobenius ℤ_[ℓ] f j Ω p q hcard n)
  let b := LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B X ℓ f j Ω F n
    (canonicalCompactSupportFrobeniusNatTrans.{0,0} ℤ_[ℓ] f j Ω p q hcard)
  have h : a ≫ c.hom = c.hom ≫ b :=
    LAdicSheaf.padicTowerCohomologyIso_hom_frobenius B X ℓ f j Ω p q hcard F n
  have h' := (lim ⋙ (U)).congr_map h
  simp only [Functor.map_comp] at h'
  let g := (geometricCompactDerivedLimit ℤ_[ℓ] Ω f j n S T e).hom
  change _ ≫ (g ≫ (U).map (lim.map c.hom)) = (g ≫ (U).map (lim.map c.hom)) ≫ (U).map (lim.map b)
  have h₁ : (L).map (lim.map (Functor.whiskerLeft S (δ))) ≫ g = g ≫ (U).map (lim.map a) :=
    geometricCompactDerivedLimit_frobenius ℤ_[ℓ] Ω f j n S T e p q hcard σ hσ
  rw [← Category.assoc, h₁, Category.assoc, Category.assoc]
  exact congrArg (g ≫ ·) h'

end DimensionGrowth.Deligne
