/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightDyadicIsogeny
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightCharacterAdicRealization

/-! Realizability of an arithmetic character tower can be used in either
direction across a dyadic isogeny. In particular the companions from
excision and Leray apply to the stable sheaf in a further direct image. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
  Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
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
local notation "i₀" => ι.comp (algebraMap ℚ_[2] Coeff)
local notation "res" => etaleModuleRestrictScalars (algebraMap ℤ_[2] (O)) Y.obj
local notation "rat" => ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[2] ℚ_[2])
local notation "limQ" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} ℤ_[2]) ⥤ _) ⋙ (rat)
local notation "fib" y:arg => (Scheme.pointSmallEtale (geometricPointAt Y.obj (y).val).hom).sheafFiber (A:=ModuleCat.{1} ℤ_[2])
local notation "Frob" F:arg y:arg => LAdicSheaf.rationalStalkFrobenius B Y 2 (F) (y).val (finite_residueField f (y).val (y).property)
local notation "act" => arithmeticMonodromyFraction (orderToCharacterField ι ψ) u D

include hY in
/-- On any lisse stratum the original coefficient-order representation
and an isogenous dyadic adic model have equivalent realizability. -/
theorem characterTower_realizable_iff_adic_of_isogeny (prec : ℕᵒᵖ ⥤ ℕᵒᵖ) [prec.Initial]
    (lc : ∀ n, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (O) Y.obj.smallEtaleTopology (D.obj n))
    (F : LAdicSheaf.{0,1} B Y 2)
    (model : DyadicallyIsogenous (LAdicSheaf.padicTower B Y 2 F) (prec ⋙ D ⋙ (res))) :
    isRealizableCharacterTower ι ψ u f D ↔ LAdicSheaf.IsIotaRealizable B Y 2 f F (i₀) := by
  obtain ⟨n,a,b,ab,ba⟩ := model
  have compare (z : closedPoints Y.obj) := @adicRawTower_reindexedStalkFrobenius B Y _ prec _ F
    (D ⋙ (res)) _ (Iso.refl _) a b n ab ba z.val (finite_residueField f z.val z.property)
  constructor
  · rintro ⟨finite,m,τ,ct,real⟩
    apply (LAdicSheaf.isIotaRealizable_iff_charpoly B Y 2 f F (i₀)).mpr
    refine ⟨LAdicSheaf.representationSheaf B Y u τ ct,LAdicSheaf.representationSheaf_isLisse B Y u τ ct,fun z q ↦ ?_⟩
    have := finite_residueField f z.val z.property
    obtain ⟨e,he⟩ := compare z
    have : Module.Finite ℚ_[2] ((limQ).obj ((D ⋙ (res)) ⋙ (fib z))) := Module.Finite.equiv e.toLinearEquiv
    have : Module.Finite ℚ_[2] ((rat).obj (limit ((D ⋙ (res)) ⋙ (fib z)))) := Module.Finite.equiv e.toLinearEquiv
    let v := Module.finBasis (L) (act).V
    let u₀ := Module.finBasis ℚ_[2] (L)
    have pol := (charpoly_intertwined e _ _ he).trans (characterMonodromy_closedDyadicCharpoly ι ψ hY u f D lc u₀ v z).symm
    change (Frob F z).charpoly = _ at pol
    rw [pol,charpoly_rationalStalkFrobenius_representationSheaf_eq B Y u f τ ct z]
    exact real z q
  · intro real
    exact characterTower_realizable_of_adicStalks ι ψ B hY f u D lc F real compare

end DimensionGrowth.Deligne
