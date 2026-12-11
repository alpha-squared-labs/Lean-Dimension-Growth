/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightGeometricRowComparisons
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightLerayFiniteLevels

/-! Realizable finite lisse rows of two consecutive compact images yield
the original compact row of the composite. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 280000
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

local instance qsNoetherian (T : Scheme.{0}) [IsNoetherian T] : QuasiSeparatedSpace T :=
  @IsLocallyNoetherian.quasiSeparatedSpace T (IsNoetherian.toIsLocallyNoetherian)

omit [AlgebraicGeometry.IsNoetherian Y] [IrreducibleSpace Y] in
/-- Finite lisse precision levels transport across a whole diagram isomorphism. -/
theorem FiniteLissePrecisionAt.of_iso {D T : ℕᵒᵖ ⥤ Sh Y} (l : lf D) (e : D ≅ T) : lf T :=
  ⟨fun t ↦ isFiniteTypeLocallyConstant_congr _ _ (e.app t) (l.lisse t),fun t ↦ by
    have := l.finite t
    exact Finite.of_equiv _ ((F).mapIso (e.app t)).toLinearEquiv.toEquiv⟩

omit [AlgebraicGeometry.IsNoetherian Y] in
include unib in
theorem finiteRealizable_of_iso {D T : ℕᵒᵖ ⥤ Sh Y} (e : D ≅ T) (l : lf D) (r : real D) : lf T ∧ real T :=
  let lt := FiniteLissePrecisionAt.of_iso ι ψ x l e
  ⟨lt,characterTower_realizable_of_iso ι ψ unib x f e l lt r⟩

variable (g : W ⟶ Y) [IsSeparated g] [LocallyOfFiniteType g] (J : CompactificationOf (Over.mk g))

include unib in
/-- At the chosen mark, the usual iterated rows give both the lisse finite
levels and the companion of the original compact row of the composite. -/
theorem characterComposite_compactRow (p : X ⟶ W) [IsSeparated p] [LocallyOfFiniteType p]
    (L : CompactificationOf (Over.mk p)) (M : CompactificationOf (Over.mk (p ≫ g)))
    (D : ℕᵒᵖ ⥤ Sh X) (ht : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj t) = 0) (i : ℕ)
    (finiteRows : ∀ b : ℕ, b ≤ i → ∀ a : ℤ, lf ((D ⋙ row p L b) ⋙ row g J a))
    (re : ∀ b : ℕ, b ≤ i → real ((D ⋙ row p L b) ⋙ row g J ((i:ℤ)-b))) :
    lf (D ⋙ row (p ≫ g) M i) ∧ real (D ⋙ row (p ≫ g) M i) := by
  let E := D ⋙ DerivedCategory.Plus.singleFunctor _ (0:ℤ) ⋙ derivedLowerShriek.{0,0} p L (O)
  let cmp (a b : ℤ) := Functor.isoWhiskerRight (Functor.isoWhiskerLeft D (lowerShriekHomologyIsoSingle (O) p L b)) (row g J a)
  have ge (t : ℕᵒᵖ) : (E.obj t).IsGE 0 := isGE_derivedLowerShriek_obj (O) p L _ 0
  obtain ⟨lt,rt⟩ := characterLeray_finiteLisse_realizable ι ψ unib x f g J E i ge
    (fun b le a ↦ FiniteLissePrecisionAt.of_iso ι ψ x (finiteRows b le a) (cmp a b))
    (fun b le ↦ (finiteRealizable_of_iso ι ψ unib x f (cmp ((i:ℤ)-b) b) (finiteRows b le _) (re b le)).2)
  exact finiteRealizable_of_iso ι ψ unib x f (compactRow_compositionIso p g L J M D ht i).symm lt rt

end DimensionGrowth.Deligne
