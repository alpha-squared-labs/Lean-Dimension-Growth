/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricDerivedLinearNaturality
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricCompactTower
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
/-- Composition of maps that intertwine the given endomorphisms. -/
theorem composeFrobeniusSquares {C : Type*} [Category* C] {X Y Z : C}
    {x : X ⟶ X} {y : Y ⟶ Y} {z : Z ⟶ Z} {a : X ⟶ Y} {b : Y ⟶ Z}
    (h : x ≫ a = a ≫ y) (h' : y ≫ b = b ≫ z) : x ≫ (a ≫ b) = (a ≫ b) ≫ z := by
  rw [← Category.assoc, h, Category.assoc, h', Category.assoc]

private theorem coefficientFrobeniusDiagram
    {I A B C D : Type*} [Category* I] [Category* A] [Category* B] [Category* C] [Category* D]
    (H : A ⥤ C) (L : C ⥤ D) (J : A ⥤ B) (K : B ⥤ D)
    (S : I ⥤ A) (T : I ⥤ B) (V : I ⥤ D)
    (c : H ⋙ L ≅ J ⋙ K) (e : S ⋙ J ≅ T) (g : T ⋙ K ≅ V)
    (d : H ⟶ H) (f : K ⟶ K) (v : V ⟶ V)
    (h : Functor.whiskerRight d L ≫ c.hom = c.hom ≫ Functor.whiskerLeft J f)
    (w : Functor.whiskerLeft T f ≫ g.hom = g.hom ≫ v) :
    Functor.whiskerRight (Functor.whiskerLeft S d) L ≫
        (Functor.isoWhiskerLeft S c ≪≫ Functor.isoWhiskerRight e K ≪≫ g).hom =
      (Functor.isoWhiskerLeft S c ≪≫ Functor.isoWhiskerRight e K ≪≫ g).hom ≫ v := by
  apply NatTrans.ext
  funext i
  exact composeFrobeniusSquares (NatTrans.congr_app h (S.obj i))
    (composeFrobeniusSquares (f.naturality (e.hom.app i)).symm (NatTrans.congr_app w i))

/-- Transport an endomorphism of a coefficient diagram through a limit-preserving
change of coefficient universe and an equivariant isomorphism of diagrams. -/
theorem liftedLimitFrobenius
    {I C D : Type*} [Category* I] [Category* C] [Category* D]
    [HasLimitsOfShape I C] [HasLimitsOfShape I D] (L : C ⥤ D) [PreservesLimitsOfShape I L]
    (S : I ⥤ C) (V : I ⥤ D) (e : S ⋙ L ≅ V) (d : S ⟶ S) (v : V ⟶ V)
    (h : Functor.whiskerRight d L ≫ e.hom = e.hom ≫ v) :
    L.map (lim.map d) ≫ (preservesLimitIso L S ≪≫ lim.mapIso e).hom =
      (preservesLimitIso L S ≪≫ lim.mapIso e).hom ≫ lim.map v :=
  composeFrobeniusSquares ((preservesLimitNatIso L).hom.naturality d)
    ((lim.map_comp _ _).symm.trans ((lim.congr_map h).trans (lim.map_comp _ _)))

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
local notation "L" => ModuleCat.uliftFunctor.{1,0} ℤ_[ℓ]
local notation "J" => sheafCompose X.obj.smallEtaleTopology (L)
local notation "E" => extensionByZero j.immersion ℤ_[ℓ]
local notation "T" => arithmeticPullback (πk) (A) ⋙ Sheaf.functorH.{0,0} (Jk) n
local notation "H" => (E) ⋙ realizedLinearFunctor ℤ_[ℓ] (T)
local notation "D" => compactSupportSheafCohomology ℤ_[ℓ] f j Ω (n : ℤ)
local notation "Q" => ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])

variable (F : LAdicSheaf B X ℓ) (S : ℕᵒᵖ ⥤ Sheaf X.obj.smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ]))
  (e : S ⋙ sheafCompose X.obj.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} ℤ_[ℓ]) ≅
    LAdicSheaf.padicTower B X ℓ F)

/-- The diagram of small geometric groups, with its original coefficient action
and its actual transition maps, computes the finite-level system of the lisse sheaf. -/
def lisseGeometricCompactDiagram : (S ⋙ (H)) ⋙ (L) ≅
    LAdicSheaf.geometricCompactlySupportedCohomologySystem B X ℓ f j Ω F n :=
  Functor.isoWhiskerLeft S (geometricCompactDerivedLinearIso ℤ_[ℓ] Ω f j n) ≪≫
    Functor.isoWhiskerRight e (D) ≪≫ LAdicSheaf.padicTowerCohomologyIso B X ℓ f j Ω F n

/-- The integral comparison respects the module structure before extending scalars. -/
def lisseGeometricCompactIntegralIso : (L).obj (limit (S ⋙ (H))) ≅
    LAdicSheaf.geometricCompactlySupportedCohomology B X ℓ f j Ω F n :=
  preservesLimitIso (L) (S ⋙ (H)) ≪≫ lim.mapIso (lisseGeometricCompactDiagram B X ℓ Ω f j n F S e)

/-- Rational comparison for the original small geometric compact groups. -/
def lisseGeometricCompactRationalIso : (Q).obj ((L).obj (limit (S ⋙ (H)))) ≅
    LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j Ω F n :=
  (Q).mapIso (lisseGeometricCompactIntegralIso B X ℓ Ω f j n F S e)

variable (p q : ℕ) [Fact p.Prime] [CharP k p] [CharP Ω p]
  (hcard : Fintype.card k = p ^ q) (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ x, σ x = x ^ Fintype.card k)
local notation "sk" => IsPullback.of_hasPullback j.toBase (specAlgebraMap k Ω)
local notation "δ" => deckCohomology (πk) (baseChangedConstantIso (sk) σ.symm)
  (baseChangedConstantIso_projection (sk) σ.symm) n
local notation "d" => Functor.whiskerLeft (E) (realizedLinearAction ℤ_[ℓ] (T) (δ))
local notation "φ" => compactSupportSheafFrobenius ℤ_[ℓ] f j Ω p q hcard (n : ℤ)
local notation "b" => LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B X ℓ f j Ω F n
  (canonicalCompactSupportFrobeniusNatTrans.{0,0} ℤ_[ℓ] f j Ω p q hcard)

include hσ in
theorem lisseGeometricCompactDiagram_frobenius :
    Functor.whiskerRight (Functor.whiskerLeft S (d)) (L) ≫ (lisseGeometricCompactDiagram B X ℓ Ω f j n F S e).hom =
      (lisseGeometricCompactDiagram B X ℓ Ω f j n F S e).hom ≫ (b) :=
  coefficientFrobeniusDiagram (H) (L) (J) (D) S (LAdicSheaf.padicTower B X ℓ F)
    (LAdicSheaf.geometricCompactlySupportedCohomologySystem B X ℓ f j Ω F n)
    (geometricCompactDerivedLinearIso ℤ_[ℓ] Ω f j n) e (LAdicSheaf.padicTowerCohomologyIso B X ℓ f j Ω F n)
    (d) (φ) (b) (geometricCompactDerivedLinearIso_frobenius ℤ_[ℓ] Ω f j n p q hcard σ hσ)
    (LAdicSheaf.padicTowerCohomologyIso_hom_frobenius B X ℓ f j Ω p q hcard F n)

include hσ in
/-- Equivariance of the integral linear comparison on the actual inverse limits. -/
theorem lisseGeometricCompactIntegralIso_frobenius :
    (L).map (lim.map (Functor.whiskerLeft S (d))) ≫ (lisseGeometricCompactIntegralIso B X ℓ Ω f j n F S e).hom =
      (lisseGeometricCompactIntegralIso B X ℓ Ω f j n F S e).hom ≫
        LAdicSheaf.geometricCompactlySupportedFrobenius B X ℓ f j Ω p q hcard F n :=
  liftedLimitFrobenius (L) (S ⋙ (H)) _ (lisseGeometricCompactDiagram B X ℓ Ω f j n F S e)
    (Functor.whiskerLeft S (d)) (b) (lisseGeometricCompactDiagram_frobenius B X ℓ Ω f j n F S e p q hcard σ hσ)

include hσ in
/-- After tensoring with the ℓ-adic field, the geometric action remains the
canonical rational Stacks Frobenius. -/
theorem lisseGeometricCompactRationalIso_frobenius :
    (Q).map ((L).map (lim.map (Functor.whiskerLeft S (d)))) ≫
        (lisseGeometricCompactRationalIso B X ℓ Ω f j n F S e).hom =
      (lisseGeometricCompactRationalIso B X ℓ Ω f j n F S e).hom ≫
        LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j Ω p q hcard F n :=
  ((Q).map_comp _ _).symm.trans (((Q).congr_map
    (lisseGeometricCompactIntegralIso_frobenius B X ℓ Ω f j n F S e p q hcard σ hσ)).trans
      ((Q).map_comp _ _))

end DimensionGrowth.Deligne
