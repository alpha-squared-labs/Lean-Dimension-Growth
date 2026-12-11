/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightCompositeTargetOpen

/-! Compact composition when the first target is restricted to an
intermediate chart before applying the second proper-support image. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 6000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
attribute [local instance] qsNoetherian

variable {k K : Type} [Field k] [Fintype k] [Field K] [Finite K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
  {X M W Y X' : Scheme.{0}} [IsNoetherian X'] [IsNoetherian W] [IsNoetherian Y]
  (p : X ⟶ M)
  (J : CompactificationOf (Over.mk p)) (j : W ⟶ M)
  (h : W ⟶ Y) [IsSeparated h] [LocallyOfFiniteType h] (L : CompactificationOf (Over.mk h))
  (q : X' ⟶ W) [IsSeparated q] [LocallyOfFiniteType q] [QuasiCompact q] (a : X' ⟶ X)
  (sq : IsPullback a q p j) (T : CompactificationOf (Over.mk q))
  (N : CompactificationOf (Over.mk (q ≫ h)))
  (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X)
  (ht : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj t) = 0)
  (U : Y.Opens) [IrreducibleSpace U.toScheme] (uni : IsGeometricallyUnibranch U.toScheme)
  (x : GeometricPoint U.toScheme) (f : U.toScheme ⟶ Spec (.of K)) [LocallyOfFiniteType f]
local notation "O" => ↥(characterOrder ι ψ)
local notation "row" g:arg J:arg q:arg => lowerShriekHomology (O) (g) (J) (q)
local notation "pull" j:arg => etaleModuleInverseImage.{0,0} (O) (j)
local notation "lf" T:arg => FiniteLissePrecisionAt ι ψ x (T)
local notation "real" T:arg => isRealizableCharacterTower ι ψ x f (T)
local notation "doubleRow" b:arg s:arg => ((D ⋙ row p J b ⋙ pull j) ⋙ row h L s) ⋙ pull U.ι
local notation "totalRow" i:arg => ((D ⋙ pull a) ⋙ row (q ≫ h) N i) ⋙ pull U.ι

include uni ht sq T in
/-- Recover the original composite on the intermediate chart from the
rows calculated before the first base change. -/
theorem characterComposite_onIntermediateSquare (i : ℕ)
    (l : ∀ b : ℕ, b ≤ i → ∀ s : ℤ, lf (doubleRow b s))
    (r : ∀ b : ℕ, b ≤ i → real (doubleRow b ((i:ℤ)-b))) :
    lf (totalRow i) ∧ real (totalRow i) := by
  have ht' (t : ℕᵒᵖ) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 ((pull a).obj (D.obj t)) = 0 := by
    obtain ⟨m,pos,ann⟩ := ht t
    exact ⟨m,pos,by rw [←(pull a).map_id,←Functor.map_nsmul,ann,Functor.map_zero]⟩
  let first (b : ℤ) := compactRow_arbitraryBaseChangeIso sq J T D ht b ≪≫
    Functor.associator D (row p J b) (pull j)
  let e (b s : ℤ) := Functor.isoWhiskerRight (Functor.isoWhiskerRight (first b) (row h L s)) (pull U.ι)
  exact characterComposite_onOpen ι ψ q h T L N (D ⋙ pull a) ht' U uni x f i
    (fun b le s ↦ FiniteLissePrecisionAt.of_iso ι ψ x (l b le s) (e b s).symm)
    (fun b le ↦ (finiteRealizable_of_iso ι ψ uni x f (e b ((i:ℤ)-b)).symm (l b le _) (r b le)).2)

end DimensionGrowth.Deligne
