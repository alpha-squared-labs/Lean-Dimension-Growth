/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightEtaleGenericOrderRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightPulledOrderModel
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightReducedBaseChangeRows

/-! A finite étale open on a reduced cartesian source computes the original
compact order towers after arbitrary finite-type parameter change. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 320000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace qsNoetherian
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (B : BigEtaleSite.{0}) {X S Y T Z : B.Scheme} [IsNoetherian X.obj]
    [IsNoetherian Y.obj] [IsNoetherian T.obj] [IsNoetherian Z.obj]
local notation "O" => ↥(characterOrder ι ψ)
local notation "pull" h:arg => etaleModuleInverseImage.{0,0} (O) (h)
variable (g : X ⟶ S) [LocallyOfFiniteType (B.inclusion.map g)] (J : CompactificationOf (Over.mk (B.inclusion.map g)))
    (τ : T ⟶ S) [LocallyOfFiniteType (B.inclusion.map τ)] (a : Y ⟶ X) [LocallyOfFiniteType (B.inclusion.map a)]
    (h : Y ⟶ T) [IsSeparated (B.inclusion.map h)] [LocallyOfFiniteType (B.inclusion.map h)]
    (sq : IsPullback (B.inclusion.map a) (B.inclusion.map h) (B.inclusion.map g) (B.inclusion.map τ)) (r : Z ⟶ Y) [IsClosedImmersion (B.inclusion.map r)] [Surjective (B.inclusion.map r)]
    (L : CompactificationOf (Over.mk ((B.inclusion.map r) ≫ (B.inclusion.map h)))) (f : S.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X.obj)
    (lc : ∀ t, IsFiniteTypeLocallyConstant (characterOrder ι ψ) X.obj.smallEtaleTopology (D.obj t))
    (kill : ∀ t, ∃ n : ℕ, (2^n : ℕ) • 𝟙 (D.obj t) = 0) (G : LAdicSheaf.{0,1} B X 2)
    (lisse : G.IsLisse) (real : LAdicSheaf.IsIotaRealizable B X 2 ((B.inclusion.map g) ≫ f) G (ι.comp (algebraMap ℚ_[2] Coeff)))
    (prec : ℕᵒᵖ ⥤ ℕᵒᵖ) [prec.Initial] (model : DyadicallyIsogenous (LAdicSheaf.padicTower B X 2 G)
      (prec ⋙ D ⋙ etaleModuleRestrictScalars (algebraMap ℤ_[2] (characterOrder ι ψ)) X.obj))

include sq lc kill lisse real model L in
/-- A finite étale open of a thickening-invariant source model controls all
degrees and all precisions in the pullback of the original compact rows. -/
theorem compactOrderRows_on_reducedFiniteEtaleChart (W : T.obj.Opens) [IrreducibleSpace W.toScheme]
    (ub : IsGeometricallyUnibranch W.toScheme) (w : GeometricPoint W.toScheme)
    [IsFinite (((B.inclusion.map r) ≫ (B.inclusion.map h)) ∣_ W)] [Etale (((B.inclusion.map r) ≫ (B.inclusion.map h)) ∣_ W)] (i : ℤ) :
    finiteRealizableOnOpen ι ψ (B.inclusion.map τ ≫ f) ((D ⋙ lowerShriekHomology (O) (B.inclusion.map g) J i) ⋙ pull (B.inclusion.map τ)) W w := by
  have : IsNoetherian (B.inclusion.obj Z) := ‹IsNoetherian Z.obj›
  have : IsNoetherian (B.inclusion.obj Y) := ‹IsNoetherian Y.obj›
  have : IsNoetherian (B.inclusion.obj T) := ‹IsNoetherian T.obj›
  have fin := ((IsClosedImmersion.iff_isFinite_and_mono _).mp ‹IsClosedImmersion (B.inclusion.map r)›).1
  have : LocallyOfFiniteType (B.inclusion.map r) := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mp fin).2
  let m : Z ⟶ X := r ≫ a
  let p : Z ⟶ T := r ≫ h
  have : LocallyOfFiniteType (B.inclusion.map m) := locallyOfFiniteType_comp (B.inclusion.map r) (B.inclusion.map a)
  have : LocallyOfFiniteType (B.inclusion.map p) := locallyOfFiniteType_comp (B.inclusion.map r) (B.inclusion.map h)
  have : IsFinite ((B.inclusion.map p) ∣_ W) := ‹IsFinite (((B.inclusion.map r) ≫ (B.inclusion.map h)) ∣_ W)›
  have : Etale ((B.inclusion.map p) ∣_ W) := ‹Etale (((B.inclusion.map r) ≫ (B.inclusion.map h)) ∣_ W)›
  have : JacobsonSpace (B.inclusion.obj X) := LocallyOfFiniteType.jacobsonSpace ((B.inclusion.map g) ≫ f)
  have closed (y : closedPoints Z.obj) : (B.inclusion.map m).base y.val ∈ closedPoints X.obj := (B.inclusion.map m).closedPoints_subset_preimage_closedPoints y.property
  have re := LAdicSheaf.IsIotaRealizable.inverseImage 2 ((B.inclusion.map g) ≫ f) m real closed
  have eq : (B.inclusion.map m) ≫ (B.inclusion.map g) ≫ f = (B.inclusion.map p) ≫ (B.inclusion.map τ) ≫ f := by
    change ((B.inclusion.map r) ≫ (B.inclusion.map a)) ≫ (B.inclusion.map g) ≫ f = ((B.inclusion.map r) ≫ (B.inclusion.map h)) ≫ (B.inclusion.map τ) ≫ f
    simp only [Category.assoc,sq.w_assoc]
  simp only [eq] at re
  have exp (t : ℕᵒᵖ) : ∃ n : ℕ, (2^n : ℕ) • 𝟙 ((pull (B.inclusion.map m)).obj (D.obj t)) = 0 := by
    obtain ⟨n,z⟩ := kill t
    exact ⟨n,by rw [←(pull (B.inclusion.map m)).map_id,←Functor.map_nsmul,z,Functor.map_zero]⟩
  have ht (t : ℕᵒᵖ) : ∃ n : ℕ, 0 < n ∧ n • 𝟙 (D.obj t) = 0 := by
    obtain ⟨n,z⟩ := kill t
    exact ⟨2^n,by positivity,z⟩
  have good := finiteEtaleOrderRows_onOpen ι ψ B p L ((B.inclusion.map τ) ≫ f) (D ⋙ pull (B.inclusion.map m))
    (fun t ↦ isFiniteTypeLocallyConstant_sheafPullback _ _ (O) (Stacks.EtaleCohomology.smallEtaleBaseChange (B.inclusion.map m))
      (CoverPreserving.of_isContinuous _ _ _) _ (lc t)) exp (LAdicSheaf.inverseImage m G) (lisse.inverseImage m) re prec
    (orderModel_inverseImage (algebraMap ℤ_[2] (O)) B m G D prec model) W ub w i
  let e := Functor.isoWhiskerLeft D (etaleModuleInverseImageCompIso (O) (B.inclusion.map r) (B.inclusion.map a)) ≪≫ (Functor.associator D (pull (B.inclusion.map a)) (pull (B.inclusion.map r))).symm
  let s := Functor.isoWhiskerRight e (lowerShriekHomology (O) (B.inclusion.map p) L i) ≪≫
    reducedBaseChange_compactRowIso (B.inclusion.map r) (B.inclusion.map h) (J.baseChange sq) L sq J D ht i
  exact finiteRealizable_of_iso ι ψ ub w (W.ι ≫ (B.inclusion.map τ) ≫ f) (Functor.isoWhiskerRight s (pull W.ι)) good.1 good.2

end DimensionGrowth.Deligne
