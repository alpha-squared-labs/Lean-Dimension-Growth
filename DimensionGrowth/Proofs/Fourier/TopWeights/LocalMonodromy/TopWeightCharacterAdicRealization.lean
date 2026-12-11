/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightRawCompactRealization
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightOrderDyadicFrobenius
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightCharacterTowerDevissage

/-! Real companions of the stable geometric compact image give companions
of the original character-order monodromy, including its finite dimension.
The comparison at every closed point is the full Frobenius polynomial. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
  Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
attribute [local irreducible] characterOrder characterCoefficientField

variable {k K : Type} [Field k] [Fintype k] [Field K] [Finite K]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (B : BigEtaleSite.{0}) {Y : B.Scheme}
    [IsNoetherian Y.obj] [IrreducibleSpace Y.obj] (hY : IsGeometricallyUnibranch Y.obj)
    (f : Y.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f] (u : GeometricPoint Y.obj)
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) Y.obj)
local notation "O" => ↥(characterOrder ι ψ)
local notation "L" => ↥(characterCoefficientField ι ψ)
local notation "real₀" => ι.comp (algebraMap ℚ_[2] Coeff)
local notation "res" => etaleModuleRestrictScalars (algebraMap ℤ_[2] (O)) Y.obj
local notation "rat" => ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[2] ℚ_[2])
local notation "limQ" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} ℤ_[2]) ⥤ _) ⋙ (rat)
local notation "fib" y:arg => (Scheme.pointSmallEtale (geometricPointAt Y.obj (y).val).hom).sheafFiber (A:=ModuleCat.{1} ℤ_[2])
local notation "M" y:arg => (limQ).obj ((D ⋙ (res)) ⋙ (fib y))
local notation "T" y:arg => (limQ).map (Functor.whiskerLeft (D ⋙ (res)) (frobeniusStalkFunctor (ModuleCat.{1} ℤ_[2]) Y.obj (y).val))
local notation "lisse" => ∀ n, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (O) Y.obj.smallEtaleTopology (D.obj n)
local notation "act" => arithmeticMonodromyFraction (orderToCharacterField ι ψ) u D

include hY in
/-- Identification with an adic Frobenius and its companion supplies
finite dimension at the mark and realizability of the character tower. -/
theorem characterTower_realizable_of_adicStalks (lc : lisse) (F : LAdicSheaf.{0,1} B Y 2)
    (real : LAdicSheaf.IsIotaRealizable B Y 2 f F (real₀))
    (compare : ∀ y : closedPoints Y.obj, letI := finite_residueField f y.val y.property
      ∃ e : ModuleCat.of ℚ_[2] (LAdicSheaf.rationalStalkLeft B Y 2 F (geometricPointAt Y.obj y.val)) ≅ M y,
        ModuleCat.ofHom (LAdicSheaf.rationalStalkFrobenius B Y 2 F y.val inferInstance) ≫ e.hom = e.hom ≫ T y) :
    isRealizableCharacterTower ι ψ u f D := by
  have finite (y : closedPoints Y.obj) : Module.Finite ℚ_[2] (M y) := Module.Finite.equiv (compare y).choose.toLinearEquiv
  have : JacobsonSpace Y.obj := LocallyOfFiniteType.jacobsonSpace f
  have : Nonempty Y.obj := IrreducibleSpace.toNonempty
  obtain ⟨y,-,closed⟩ := nonempty_inter_closedPoints (X:=Y.obj) Set.univ_nonempty isOpen_univ.isLocallyClosed
  have h : Module.Finite (L) (act).V :=
    characterMonodromy_finite_of_dyadicStalk ι ψ hY u f D lc ⟨y,closed⟩ (finite ⟨y,closed⟩)
  let b := Module.finBasis ℚ_[2] (L)
  let v := Module.finBasis (L) (act).V
  refine ⟨h,representation_realizable_of_lisseSource B Y f (real₀) u _ F real (fun z ↦ ?_)⟩
  have := finite_residueField f z.val z.property
  have : Module.Finite ℚ_[2] (M z) := finite z
  have : Module.Finite ℚ_[2] ((rat).obj (limit ((D ⋙ (res)) ⋙ (fib z)))) := finite z
  obtain ⟨e,eqn⟩ := compare z
  exact (charpoly_intertwined e _ _ eqn).trans (characterMonodromy_closedDyadicCharpoly ι ψ hY u f D lc b v z).symm

variable {X W X' : B.Scheme} [IsNoetherian X.obj] [IsNoetherian X'.obj]
    (g : X ⟶ W) (J : CompactificationOf (Over.mk (B.inclusion.map g)))
    (g' : X' ⟶ Y) [LocallyOfFiniteType (B.inclusion.map g')] [QuasiCompact (B.inclusion.map g')] [IsSeparated (B.inclusion.map g')]
    (J' : CompactificationOf (Over.mk (B.inclusion.map g'))) (j : X' ⟶ X) (v : Y ⟶ W)
    (sq : IsPullback (B.inclusion.map j) (B.inclusion.map g') (B.inclusion.map g) (B.inclusion.map v))
    (G : LAdicSheaf.{0,1} B X 2) (i : ℕ)
local notation "stable" => LAdicSheaf.higherDirectImageShriek B 2 g' J' (LAdicSheaf.inverseImage j G) i
local notation "raw" => (LAdicSheaf.padicTower B X 2 G ⋙ lowerShriekHomology ℤ_[2] (B.inclusion.map g) J i) ⋙
  etaleModuleInverseImage.{0,0} ℤ_[2] (B.inclusion.map v)

include hY sq in
/-- The compact direct image in a Cartesian square realizes the original
order row when their positive dyadic precision diagrams agree. -/
theorem characterTower_realizable_of_adicCompactBaseChange (prec : ℕᵒᵖ ⥤ ℕᵒᵖ) [prec.Initial] (lc : lisse)
    (e : prec ⋙ D ⋙ (res) ≅ (raw))
    (real : LAdicSheaf.IsIotaRealizable B Y 2 f (stable) (real₀)) :
    isRealizableCharacterTower ι ψ u f D := by
  apply characterTower_realizable_of_adicStalks ι ψ B hY f u D lc (stable) real
  intro y
  have := finite_residueField f y.val y.property
  exact rawCompactRow_baseChange_stalkFrobenius B g J g' J' j v sq G i prec (D ⋙ (res)) e y.val

end DimensionGrowth.Deligne
