/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightAdicRealizationDescent
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightCompactTowerIsogenies
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightSignedCompactOpen
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightImmersedSourceRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightSignedOrderCurveRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericPrecisionRows
import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOrderTorsion
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSignedAdicCompactRows
import all DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightSmoothCurveFamilyLocus

/-! Geometric stable models for inner compact rows of any dimension
on the parameter open supplied by a lower-dimensional induction hypothesis. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier DimensionGrowth.Fourier KummerSign
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
attribute [local irreducible] characterOrder characterCoefficientField

variable {k K A : Type} [Field k] [Fintype k] [Field K] [Fintype K] [CommRing A] [Algebra k A]
    [Nontrivial A] [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] [IsNoetherianRing A]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r u : A) (unit : IsUnit u) (two : IsUnit (2:A))
    (et : Algebra.Etale A (Cover u)) (x : GeometricPoint (Spec (.of A))) (B : BigEtaleSite.{0})
    (hA : B.Contains (Spec (.of A))) (W : B.Scheme) [IsNoetherian W.obj] [IsIntegral W.obj] [IsNormal W.obj]
    (g : B.obj (Spec (.of A)) hA ⟶ W) [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
    [IsSeparated (B.inclusion.map g)]
    (J : CompactificationOf (Over.mk (B.inclusion.map g))) (f : W.obj ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
local notation "X₀" => B.obj (Spec (.of A)) hA
local notation "O" => ↥(characterOrder ι ψ)
local notation "P" => positivePrecision ⋙ signedPrecisionDiagram ι ψ u et r
local notation "G" => signedOrderAdicSheaf (L:=k) ι ψ r u unit two x B hA
local notation "i₀" => ι.comp (algebraMap ℚ_[2] Coeff)
local notation "row" i:arg => (P) ⋙ lowerShriekHomology (O) (B.inclusion.map g) J (i)


private theorem rows_inside {T V : Scheme.{0}} [IrreducibleSpace V] (h : T ⟶ Spec (.of K)) [LocallyOfFiniteType h]
    (U : T.Opens) [IsNormal U.toScheme] [IrreducibleSpace U.toScheme] (x : GeometricPoint U.toScheme)
    (j : V ⟶ T) [IsOpenImmersion j] (inU : Set.range j.base ⊆ (U : Set T))
    (y : GeometricPoint V) (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) T) (good : finiteRealizableOnOpen ι ψ h D U x) :
    let E := D ⋙ etaleModuleInverseImage (O) j
    FiniteLissePrecisionAt ι ψ y E ∧ isRealizableCharacterTower ι ψ y (j ≫ h) E := by
  let v := IsOpenImmersion.lift U.ι j (by rwa [U.range_ι])
  have fac : v ≫ U.ι=j := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion v := @IsOpenImmersion.of_comp _ _ _ v U.ι inferInstance (fac ▸ inferInstance)
  have : IsNormal V := isNormal_of_isOpenImmersion v
  have deg (t : closedPoints V) : residueFieldMapDegree v t = 1 := by
    let := (v.residueFieldMap t.val).hom.toAlgebra
    exact Module.finrank_of_bijective_algebraMap (ConcreteCategory.bijective_of_isIso (v.residueFieldMap t.val))
  obtain ⟨lc,re⟩ := finiteRealizable_pullback_degree_one ι ψ isGeometricallyUnibranch_of_isNormal isGeometricallyUnibranch_of_isNormal
    x v y _ good.1 (U.ι ≫ h) deg good.2
  have eq : v ≫ U.ι ≫ h=j ≫ h := by rw [←Category.assoc,fac]
  simp only [eq] at re
  let iso := Functor.associator D _ _ ≪≫ Functor.isoWhiskerLeft D ((etaleModuleInverseImageCompIso (O) v U.ι).symm ≪≫
    eqToIso (congrArg (etaleModuleInverseImage.{0,0} (O)) fac))
  exact finiteRealizable_of_iso ι ψ isGeometricallyUnibranch_of_isNormal y (j ≫ h) iso lc re

private theorem compactWeightsOnOpenPullback {B : BigEtaleSite.{0}} {K : Type} [Field K] [Fintype K]
    (p n : ℕ) [Fact p.Prime] [CharP K p] (card : Fintype.card K = p^n) (hp : 2 ≠ p) (ι : ℚ_[2] →+* ℂ)
    (X W V Y : B.Scheme) [IsNoetherian X.obj] [IsNoetherian Y.obj] [IsNoetherian V.obj]
    (g : X ⟶ W) [LocallyOfFiniteType (B.inclusion.map g)]
    (f : W.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (F : LAdicSheaf.{0,1} B X 2) (w : ℤ) (hl : F.IsLisse)
    (hm : LAdicSheaf.IsPointwiseMixedOfWeightLE B X 2 (B.inclusion.map g ≫ f) F (p^n) ι w)
    (hr : LAdicSheaf.IsIotaRealizable B X 2 (B.inclusion.map g ≫ f) F ι)
    (j : V ⟶ W) [IsOpenImmersion (B.inclusion.map j)] (a : Y ⟶ X) (g' : Y ⟶ V)
    [LocallyOfFiniteType (B.inclusion.map g')] [QuasiCompact (B.inclusion.map g')] [IsSeparated (B.inclusion.map g')]
    (J : CompactificationOf (Over.mk (B.inclusion.map g')))
    (sq : IsPullback (B.inclusion.map a) (B.inclusion.map g') (B.inclusion.map g) (B.inclusion.map j)) (i : ℕ) :
    LAdicSheaf.IsPointwiseMixedOfWeightLE B V 2 (B.inclusion.map j ≫ f)
      (LAdicSheaf.higherDirectImageShriekFamily B 2 g' J (LAdicSheaf.inverseImage a F) i) (p^n) ι (w+i) := by
  have : IsOpenImmersion (B.inclusion.map a) := MorphismProperty.of_isPullback sq.flip inferInstance
  have closed := mem_closedPoints_of_isOpenImmersion (B.inclusion.map a) (B.inclusion.map g ≫ f)
  have eq : B.inclusion.map a ≫ B.inclusion.map g ≫ f = B.inclusion.map g' ≫ B.inclusion.map j ≫ f := by
    rw [← Category.assoc,sq.w,Category.assoc]
  apply compactDirectImage_pointwiseWeights B p n card hp ι Y V g' J _ _ w (hl.inverseImage a)
  · exact (LAdicSheaf.IsPointwiseMixedOfWeightLE.inverseImage X 2 a (B.inclusion.map g ≫ f) hm closed).congr eq
  · exact LAdicSheaf.IsIotaRealizable.inverseImage 2 (B.inclusion.map g ≫ f) a hr closed

include unit two x in
/-- Every cartesian restriction to the chosen intermediate open provides
the stable models and comparisons for all the inner degrees at once. -/
theorem signedInnerRows_stableModelsOnOpen (odd : ringChar k ≠ 2)
    (p n : ℕ) [Fact p.Prime] [CharP K p] (card : Fintype.card K = p^n) (hp : 2 ≠ p)
    (realRows : denseCompactOrderRows ι ψ f (B.inclusion.map g) J (P)) :
    ∃ V₀ : W.obj.Opens, (V₀ : Set W.obj).Nonempty ∧
      ∀ (V Y : B.Scheme) [IsNoetherian V.obj] [IsNoetherian Y.obj]
      (j : V ⟶ W) [IsOpenImmersion (B.inclusion.map j)], Set.range (B.inclusion.map j).base ⊆ (V₀ : Set W.obj) →
      ∀ (a : Y ⟶ (X₀)) (g' : Y ⟶ V) [LocallyOfFiniteType (B.inclusion.map g')]
        [QuasiCompact (B.inclusion.map g')] [IsSeparated (B.inclusion.map g')] (J' : CompactificationOf (Over.mk (B.inclusion.map g'))),
        IsPullback (B.inclusion.map a) (B.inclusion.map g') (B.inclusion.map g) (B.inclusion.map j) →
        ∀ [IrreducibleSpace V.obj], IsGeometricallyUnibranch V.obj → ∀ (y : GeometricPoint V.obj) (i : ℕ),
          let T := LAdicSheaf.higherDirectImageShriek B 2 g' J' (LAdicSheaf.inverseImage a (G)) i
          let D := (row i) ⋙ etaleModuleInverseImage (O) (B.inclusion.map j)
          let fV := B.inclusion.map j ≫ f
          FiniteLissePrecisionAt ι ψ y D ∧ isRealizableCharacterTower ι ψ y fV D ∧
            T.IsLisse ∧ LAdicSheaf.IsPointwiseMixedOfWeightLE B V 2 fV T (p^n) (i₀) i ∧
            DyadicallyIsogenous (LAdicSheaf.padicTower B V 2 T)
              (D ⋙ etaleModuleRestrictScalars (algebraMap ℤ_[2] (O)) V.obj) := by
  obtain ⟨M,wa,⟨w,wm⟩,rows⟩ := realRows
  have : Nonempty M.toScheme := ⟨⟨w,wm⟩⟩
  have : IsIntegral M.toScheme := isIntegral_of_isOpenImmersion M.ι
  have : IsNormal M.toScheme := isNormal_of_isOpenImmersion M.ι
  let η := geometricPointAt M.toScheme ⟨w,wm⟩
  have : IsNoetherian (X₀).obj := inferInstanceAs (IsNoetherian (Spec (.of A)))
  have loc := LAdicSheaf.higherDirectImageLisseLocusInput_higherDirectImageShriek B 2 (lowerShriekConstructibilityInput B)
  obtain ⟨V₁,j₁,o₁,⟨x₁⟩,lisse⟩ := loc (X₀) W g (G) (Fourier.signedOrderAdic_isLisse (L:=k) ι ψ r u unit two x B hA) (inferInstance : Nonempty W.obj)
  let O₁ := (B.inclusion.map j₁).opensRange
  refine ⟨O₁ ⊓ M,nonempty_preirreducible_inter O₁.isOpen M.isOpen ⟨_,Set.mem_range_self x₁⟩ ⟨w,wm⟩,?_⟩
  intro V Y _ _ j _ sub a g' _ _ _ J' sq _ uni y i
  obtain ⟨b,ob,eb⟩ := DimensionGrowth.openLift j j₁ (fun _ h ↦ (sub h).1)
  have ls := lisse V Y b a g' J' ob (eb ▸ sq) i
  have : IrreducibleSpace (B.inclusion.obj V) := ‹IrreducibleSpace V.obj›
  have existsRows : FiniteLissePrecisionAt ι ψ y ((row i) ⋙ etaleModuleInverseImage (O) (B.inclusion.map j)) ∧ isRealizableCharacterTower ι ψ y (B.inclusion.map j ≫ f) ((row i) ⋙ etaleModuleInverseImage (O) (B.inclusion.map j)) := rows_inside ι ψ f M η (B.inclusion.map j) (fun _ h ↦ (sub h).2) y (row i) (rows η i)
  let v := B.inclusion.map j
  let D := (row i) ⋙ etaleModuleInverseImage (O) v
  let T := LAdicSheaf.higherDirectImageShriek B 2 g' J' (LAdicSheaf.inverseImage a (G)) i
  have model := compactOrderTower_adicIsogeny (algebraMap ℤ_[2] (O)) B g J g' J' a j sq (G) (P) (𝟭 _) i
    (DyadicallyIsogenous.of_iso (RatioLeray.signedPrecision_adicTowerIso ι ψ r u unit two et x B hA odd).symm)
  refine ⟨existsRows.1,existsRows.2,ls,?_,model⟩
  have orig := signedOrderAdic_weightZeroRealizable (L:=k) ι ψ r u unit two x B hA (B.inclusion.map g ≫ f) (p^n) (i₀)
  simpa only [zero_add] using compactWeightsOnOpenPullback p n card hp (i₀) (X₀) W V Y g f (G) 0
    (Fourier.signedOrderAdic_isLisse (L:=k) ι ψ r u unit two x B hA) orig.1 orig.2 j a g' J' sq i

end DimensionGrowth.Deligne
