/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericZeroOrderRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightExcisionCommonOpen

/-! A boundary of generic fibre dimension at most zero contributes
realizable finite lisse rows to localization for the original order tower. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.Frobenius Stacks.ConstantSheaf Topology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 310000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace qsNoetherian
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (B : BigEtaleSite.{0}) {U Z X S : B.Scheme} [IsNoetherian U.obj] [IsNoetherian Z.obj] [IsNoetherian X.obj] [IsNoetherian S.obj]
    [IsIntegral S.obj] [IsNormal S.obj] (u : U ⟶ X) [IsOpenImmersion (B.inclusion.map u)]
    (z : Z ⟶ X) [IsClosedImmersion (B.inclusion.map z)] (cover : Set.range (B.inclusion.map u).base = (Set.range (B.inclusion.map z).base)ᶜ)
    (g : X ⟶ S) [IsSeparated (B.inclusion.map g)] [LocallyOfFiniteType (B.inclusion.map g)]
    (J : CompactificationOf (Over.mk (B.inclusion.map g))) (L : CompactificationOf (Over.mk (B.inclusion.map u ≫ B.inclusion.map g)))
    (M : CompactificationOf (Over.mk (B.inclusion.map z ≫ B.inclusion.map g))) (f : S.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X.obj)
    (lc : ∀ t, IsFiniteTypeLocallyConstant (characterOrder ι ψ) X.obj.smallEtaleTopology (D.obj t))
    (kill : ∀ t, ∃ n : ℕ, (2^n : ℕ) • 𝟙 (D.obj t) = 0) (G : LAdicSheaf.{0,1} B X 2)
    (lisse : G.IsLisse) (real : LAdicSheaf.IsIotaRealizable B X 2 (B.inclusion.map g ≫ f) G (ι.comp (algebraMap ℚ_[2] Coeff)))
    (prec : ℕᵒᵖ ⥤ ℕᵒᵖ) [prec.Initial] (model : DyadicallyIsogenous (LAdicSheaf.padicTower B X 2 G)
      (prec ⋙ D ⋙ etaleModuleRestrictScalars (algebraMap ℤ_[2] (characterOrder ι ψ)) X.obj))
local notation "O" => ↥(characterOrder ι ψ)
local notation "pull" v:arg => etaleModuleInverseImage.{0,0} (O) (v)
local notation "branch" v:arg N:arg i:arg => restrictedCompactRow (B.inclusion.map (v)) (B.inclusion.map g) (N) D (i)

include cover M lc kill lisse real model in
/-- Localization needs only the open-piece companions once the *actual*
closed complement has generic fibre dimension at most zero. The three
compactifications may be chosen independently. -/
theorem compactOrderRows_of_zeroBoundary
    (low : topologicalKrullDim ((B.inclusion.map z ≫ B.inclusion.map g).fiber (genericPoint S.obj)) ≤ 0)
    (good : ∃ (V : S.obj.Opens) (ir : IrreducibleSpace V.toScheme), letI := ir
      ∃ v : GeometricPoint V.toScheme, ∀ i : ℤ, finiteRealizableOnOpen ι ψ f (branch u L i) V v) :
    ∃ W : S.obj.Opens, IsAffineOpen W ∧ (W : Set S.obj).Nonempty ∧ ∀ [IrreducibleSpace W.toScheme] (x : GeometricPoint W.toScheme) (i : ℤ),
      finiteRealizableOnOpen ι ψ f (D ⋙ lowerShriekHomology (O) (B.inclusion.map g) J i) W x := by
  have : IsNoetherian (B.inclusion.obj U) := ‹IsNoetherian U.obj›
  have : IsNoetherian (B.inclusion.obj Z) := ‹IsNoetherian Z.obj›
  have : IsNoetherian (B.inclusion.obj X) := ‹IsNoetherian X.obj›
  have : IsNoetherian (B.inclusion.obj S) := ‹IsNoetherian S.obj›
  have : IsIntegral (B.inclusion.obj S) := ‹IsIntegral S.obj›
  have : IsNormal (B.inclusion.obj S) := ‹IsNormal S.obj›
  let h : Z ⟶ S := z ≫ g
  have fin := ((IsClosedImmersion.iff_isFinite_and_mono _).mp ‹IsClosedImmersion (B.inclusion.map z)›).1
  have : LocallyOfFiniteType (B.inclusion.map z) := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mp fin).2
  have : LocallyOfFiniteType (B.inclusion.map h) := locallyOfFiniteType_comp (B.inclusion.map z) (B.inclusion.map g)
  have : IsSeparated (B.inclusion.map h) := inferInstanceAs (IsSeparated (B.inclusion.map z ≫ B.inclusion.map g))
  have : QuasiCompact (B.inclusion.map h) := quasiCompact_of_compactSpace _
  have : JacobsonSpace (B.inclusion.obj X) := LocallyOfFiniteType.jacobsonSpace (B.inclusion.map g ≫ f)
  have closed (a : closedPoints Z.obj) : (B.inclusion.map z).base a.val ∈ closedPoints X.obj :=
    (B.inclusion.map z).closedPoints_subset_preimage_closedPoints a.property
  have re := LAdicSheaf.IsIotaRealizable.inverseImage 2 (B.inclusion.map g ≫ f) z real closed
  have eq : B.inclusion.map z ≫ B.inclusion.map g ≫ f = B.inclusion.map h ≫ f := (Category.assoc _ _ _).symm
  simp only [eq] at re
  have exp (t : ℕᵒᵖ) : ∃ n : ℕ, (2^n : ℕ) • 𝟙 ((pull (B.inclusion.map z)).obj (D.obj t)) = 0 := by
    obtain ⟨n,e⟩ := kill t
    exact ⟨n,by rw [←(pull (B.inclusion.map z)).map_id,←Functor.map_nsmul,e,Functor.map_zero]⟩
  have ht (t : ℕᵒᵖ) : ∃ n : ℕ, 0 < n ∧ n • 𝟙 (D.obj t) = 0 := by
    obtain ⟨n,e⟩ := kill t
    exact ⟨2^n,by positivity,e⟩
  obtain ⟨A,_,⟨s,mem⟩,rows⟩ := genericZero_compactOrderRows ι ψ B h M f (D ⋙ pull (B.inclusion.map z))
    (fun t ↦ isFiniteTypeLocallyConstant_sheafPullback _ _ (O) (Stacks.EtaleCohomology.smallEtaleBaseChange (B.inclusion.map z))
      (CoverPreserving.of_isContinuous _ _ _) _ (lc t)) exp (LAdicSheaf.inverseImage z G) (lisse.inverseImage z) re prec
    (orderModel_inverseImage (algebraMap ℤ_[2] (O)) B z G D prec model) low
  have : Nonempty A.toScheme := ⟨⟨s,mem⟩⟩
  have : IsIntegral A.toScheme := isIntegral_of_isOpenImmersion A.ι
  let a := geometricPointAt A.toScheme ⟨s,mem⟩
  exact characterExcision_denseCompactRows ι ψ (B.inclusion.map u) (B.inclusion.map z) cover (B.inclusion.map g) f J L M D ht
    good ⟨A,inferInstance,a,rows a⟩

end DimensionGrowth.Deligne
