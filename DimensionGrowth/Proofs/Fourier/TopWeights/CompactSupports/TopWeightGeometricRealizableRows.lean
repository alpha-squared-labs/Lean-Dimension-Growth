/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightCompositeRealizableRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightExcisionFiniteLevels
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightSourcePieceRowComparisons

/-! Realizable compact rows of complementary source pieces reassemble
on the parameter open, allowing either piece its own compactification. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
variable {k K : Type} [Field k] [Fintype k] [Field K] [Finite K]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {X W Y : Scheme.{0}} [IsNoetherian X] [IsNoetherian W] [IsNoetherian Y]
    [IrreducibleSpace Y] (unib : IsGeometricallyUnibranch Y) (x : GeometricPoint Y)
    (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f]
local notation "O" => ↥(characterOrder ι ψ)
local notation "Sh" X:arg => EtaleModules.{0,0} (O) (X)
local notation "row" g:arg J:arg q:arg => lowerShriekHomology (O) (g) (J) (q)
local notation "pull" v:arg => etaleModuleInverseImage.{0,0} (O) (v)
local notation "lf" D:arg => FiniteLissePrecisionAt (S:=Y) ι ψ x (D)
local notation "real" D:arg => isRealizableCharacterTower (X:=Y) ι ψ x f (D)
local notation "F" => (Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} (O))

attribute [local instance] qsNoetherian

variable (g : W ⟶ Y) [IsSeparated g] [LocallyOfFiniteType g] (J : CompactificationOf (Over.mk g))

variable {U Z : Scheme.{0}} [IsNoetherian U] [IsNoetherian Z] (u : U ⟶ W) [IsOpenImmersion u]
    (z : Z ⟶ W) [IsClosedImmersion z] (cover : Set.range u.base = (Set.range z.base)ᶜ)
    (L : CompactificationOf (Over.mk (u ≫ g))) (M : CompactificationOf (Over.mk (z ≫ g)))
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) W) (tors : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj t) = 0)
local notation "openRow" i:arg => restrictedCompactRow (A:=(O)) (T:=U) (W:=W) (Y:=Y) u g L D i
local notation "closedRow" i:arg => restrictedCompactRow (A:=(O)) (T:=Z) (W:=W) (Y:=Y) z g M D i

include ι ψ J unib cover tors in
/-- On the common open of the two source pieces, the ambient compact
rows inherit finite lisse levels and real companions in every degree. -/
theorem characterExcision_geometricRows (lo : ∀ i : ℤ, lf (openRow i)) (lc : ∀ i : ℤ, lf (closedRow i))
    (i : ℤ) (ro : real (openRow i)) (rc : real (closedRow i)) : lf (D ⋙ row g J i) ∧ real (D ⋙ row g J i) := by
  let o (q : ℤ) := restrictedCompactRow_openIso u g J L D tors q
  let c (q : ℤ) := restrictedCompactRow_closedIso z g J M D tors q
  let a (q : ℤ) := FiniteLissePrecisionAt.of_iso ι ψ x (lo q) (o q)
  let b (q : ℤ) := FiniteLissePrecisionAt.of_iso ι ψ x (lc q) (c q)
  have l := finiteLissePrecision_excisionAmbient ι ψ g J u z cover D x a b i
  exact ⟨l, characterExcision_ambient ι ψ g J u z cover D unib x f i (a i) l (b i)
    (characterTower_realizable_of_iso ι ψ unib x f (o i) (lo i) (a i) ro)
    (characterTower_realizable_of_iso ι ψ unib x f (c i) (lc i) (b i) rc)⟩
end DimensionGrowth.Deligne
