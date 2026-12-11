/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralSignedGraphFamilies
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericCompactLisse
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierAdicUniversalStrata
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseRelativeKunneth
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiKummerPullback
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.GlobalStratification
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.IteratedRefinement

/-! True compact cohomology of the mixed-characteristic quadratic line.
A finite coefficient ring fixes a single stratification and component
degree bound for all residue characteristics and all cohomological degrees. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph KummerSign EllipticArtinSchreier EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
  etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

/-- The Kummer factor of the signed coefficient as an actual module on
the small étale site. Its integral sign construction works also at
coefficient characteristic two. -/
abbrev finiteKummerCoefficient {A : Type} [CommRing A] (u : A) (et : Algebra.Etale A (Cover u))
    (Λ : Type) [CommRing Λ] : EtaleModules.{0,0} Λ (Spec (.of A)) :=
  (sheafCompose (Spec (.of A)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} Λ)).obj (signSheaf u et Λ)

section Stratify
variable {A : Type} [CommRing A] [Nontrivial A] (u : A) (et : Algebra.Etale A (Cover u))
    (unit : IsUnit u) (two : IsUnit (2:A)) (Λ : Type) [CommRing Λ] [Finite Λ] [IsNoetherianRing Λ]
    (B : BigEtaleSite.{0}) (src : B.Contains (Spec (.of A))) (Y : B.Scheme)
    [CompactSpace Y.obj] [QuasiSeparatedSpace Y.obj] (π : Spec (.of A) ⟶ Y.obj)
    [IsSeparated π] [LocallyOfFinitePresentation π] [QuasiCompact π] (J : CompactificationOf (Over.mk π))
local notation "F" => finiteKummerCoefficient u et Λ
local notation "H" i:arg => PhasePair.relativeCompactCohomology Λ π J (F) i
include src unit two

/-- The actual quadratic compact direct image in all degrees is locally
constant on one stratification over the original base, which may have
mixed characteristic. -/
theorem finiteKummer_allDegreesStratification :
    ∃ s : ConstructibleStratification B Y ⊤, ∀ a i, IsFiniteTypeLocallyConstant Λ (s.piece a).obj.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} Λ (B.inclusion.map (s.inclusion a))).obj (H i)) := by
  classical
  let K := (DerivedCategory.Plus.singleFunctor _ 0).obj (F)
  let R := derivedLowerShriek.{0,0} π J Λ
  have hf : IsBigSiteConstructibleEtaleModule B (B.obj _ src) Λ (F) := by
    apply isConstructibleModuleSheaf_of_isFiniteTypeLocallyConstant
    apply (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B (B.obj _ src) Λ (F)).2
    apply Deligne.liftedModule_finiteTypeLocallyConstant
    exact (signSheaf_isLocallyLine (R:=Λ) u et unit two).mono (fun _ ⟨e⟩ ↦ Module.Finite.equiv e.symm.toLinearEquiv)
  have cons (i : ℤ) : IsBigSiteConstructibleEtaleModule B Y Λ (H i) :=
    (isConstructibleEtaleModule_homology_derivedLowerShriek_of_isConstructible B (X:=B.obj _ src) (Y:=Y) π J Λ).1 K
      (fun d ↦ ⟨isConstructibleEtaleModule_homology_singleFunctor hf d,isTorsionEtaleModule_of_finite Λ _ _⟩) i
  have : (R.obj K).IsGE 0 := isGE_derivedLowerShriek_obj Λ π J K 0
  obtain ⟨N,bound⟩ := exists_isLE_derivedLowerShriek_of_isTorsionPlus Λ π J
  have : (R.obj K).IsLE (0+(N:ℤ)) := (DerivedCategory.Plus.isLE_ι_obj_iff ..).mp
    (bound K (fun d ↦ isTorsionEtaleModule_of_finite Λ _ _) 0 inferInstance)
  let P (s : ConstructibleStratification B Y ⊤) (a : Fin s.n) (i : ℤ) :=
    IsFiniteTypeLocallyConstant Λ (s.piece a).obj.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} Λ (B.inclusion.map (s.inclusion a))).obj (H i))
  have each (d : Fin (N+1)) : ∃ s : ConstructibleStratification B Y ⊤, ∀ a,P s a d.val := by
    obtain ⟨s,hs⟩ := (isConstructibleModuleSheaf_iff_exists_stratification B Y Λ _).mp (cons d)
    exact ⟨s,fun a ↦ (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B (s.piece a) Λ _).mp
      (isFiniteTypeLocallyConstant_congr _ Λ (etaleModulesToSmallEtalePullbackIso B Λ (s.inclusion a) _).symm (hs a))⟩
  choose parts loc using each
  obtain ⟨s,refines⟩ := ConstructibleStratification.exists_refines_forall parts
  refine ⟨s,fun a i ↦ ?_⟩
  by_cases h : 0 ≤ i ∧ i ≤ N
  · let d : Fin (N+1) := ⟨i.toNat,by omega⟩
    obtain ⟨t,g,_,fac⟩ := refines d a
    have atT : IsFiniteTypeLocallyConstant Λ _ ((etaleModuleInverseImage.{0,0} Λ
        (B.inclusion.map ((parts d).inclusion t))).obj (H i)) := (show (d.val:ℤ) = i by dsimp [d]; omega) ▸ loc d t
    rw [←fac,Functor.map_comp]
    exact isFiniteTypeLocallyConstant_congr _ Λ (etaleModuleInverseImageCompObjIso Λ (B.inclusion.map g) _ _).symm
      (Katz.finiteTypeLisse_inverseImage (B.inclusion.map g) Λ _ atT)
  · have zero : IsZero (H i) := by
      by_cases neg : i < 0
      · exact DerivedCategory.Plus.isZero_homology_of_isGE (R.obj K) 0 i neg
      · exact DerivedCategory.Plus.isZero_homology_of_isLE (R.obj K) (0+(N:ℤ)) i (by omega)
    exact isFiniteTypeLocallyConstant_congr _ Λ ((etaleModuleInverseImage Λ (B.inclusion.map (s.inclusion a))).map_isZero zero).isoZero.symm
      (isFiniteTypeLocallyConstant_zero _ Λ)
end Stratify

section Cells
variable {b m p : ℕ} (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val)) (j : Fin m)
local notation "R₀" => IntegralPatternRing m b s
local notation "T" => integralSignedCellRing s m a j
local notation "u" => integralSignedCellCoordinate s m a j j
local notation "et" => (integralSignedCell_quadraticCover s m a j).1
local notation "J" => integralSignedCellIdeal s m a
local notation "D" => integralSignedCellDenominator s m a j

/-- Evaluate the actual integral Kummer sheaf at the unique lift of an
original geometric point. The comparison keeps its deck involution and
works at any finite or integral coefficient ring. -/
def integralSignedCell_signSpecialization (Λ K : Type) [CommRing Λ] [Field K] (φ : R₀ →+* K)
    (x : principalEquationPoints (J) (D) φ) (ex : Algebra.Etale K (Cover (x.val j))) :
    (arithmeticPullback (sp (principalEquationEvaluation (J) (D) φ x)) (ModuleCat.{0} Λ)).obj (signSheaf (u) (et) Λ)
      ≅ signSheaf (x.val j) ex Λ := by
  let g := principalEquationEvaluation (J) (D) φ x
  let : Algebra (T) K := g.toAlgebra
  exact signSheaf_baseChange (u) (x.val j) (integralSignedCell_evaluation s m a j j φ x) (et) ex Λ

/-- Structure map retaining the specified original parameter coordinates
together with the entire coefficient point. -/
abbrev integralSignedCellProjection (h : Fin p → Fin m) :=
  sp ((principalEquationPolynomial (J) (D)).comp (rename (R:=R₀) h).toRingHom)

theorem integralSignedCellProjection_finitePresentation (h : Fin p → Fin m) :
    LocallyOfFinitePresentation (integralSignedCellProjection s a j h) := by
  let f := (principalEquationPolynomial (J) (D)).comp (rename (R:=R₀) h).toRingHom
  let : Algebra.FiniteType ℤ (T) := integralSignedCell_finiteType s m a j
  have ft : f.FiniteType := RingHom.FiniteType.of_comp_finiteType (f:=Int.castRingHom (Poly (R₀) p))
    (show (f.comp _).FiniteType by rw [Subsingleton.elim (f.comp (Int.castRingHom (Poly (R₀) p))) (algebraMap ℤ (T))]; exact RingHom.finiteType_algebraMap.mpr inferInstance)
  let : Algebra (Poly (R₀) p) (T) := f.toAlgebra
  let : Algebra.FiniteType (Poly (R₀) p) (T) := RingHom.finiteType_algebraMap.mp ft
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr
    (Algebra.FinitePresentation.of_finiteType.mp inferInstance))

variable (h : Fin p → Fin m)
local notation "base" => Poly (IntegralPatternRing m b s) p
local notation "π" => integralSignedCellProjection s a j h

/-- For this integral format and finite coefficient ring one degree bound
precedes the residue field, coefficient point, parameter component and
cohomological degree. On the dense principal cut the actual base-changed
Kummer compact direct image is locally constant in every degree. -/
theorem integralSignedCell_fieldUniformKummerCut (Λ : Type) [CommRing Λ] [Finite Λ] [IsNoetherianRing Λ]
    (C : CompactificationOf (Over.mk (π))) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (θ : IntegralPatternRing m b s →+* K) (P : PrimeSpectrum (Poly K p)),
      ∃ d : Poly K p,d ∉ P.asIdeal ∧ d.totalDegree ≤ N ∧ complexity {z | eval z d ≠ 0} (p+(N+1)+1) ∧
        ∀ (V : Scheme.{0}) [IsReduced V] (c : V ⟶ Spec (.of (Poly K p))),
          (∀ z : V,P.asIdeal ≤ (c z).asIdeal ∧ d ∉ (c z).asIdeal) →
          ∀ (Z : Scheme.{0}) (t : Z ⟶ Spec (.of (T))) (f : Z ⟶ V)
            (sq : IsPullback t f (π) (c ≫ sp (MvPolynomial.map (σ:=Fin p) θ))) (i : ℤ),
            IsFiniteTypeLocallyConstant Λ V.smallEtaleTopology
              (PhasePair.relativeCompactCohomology Λ f (C.baseChange sq)
                ((etaleModuleInverseImage.{0,0} Λ t).obj (finiteKummerCoefficient (u) (et) Λ)) i) := by
  classical
  let B := BigEtaleSite.ofSet ({Spec (.of (T)),Spec (.of (base))} : Set Scheme.{0})
  have src : B.Contains (Spec (.of (T))) := BigEtaleSite.contains_ofSet _ (by simp)
  have mem : B.Contains (Spec (.of (base))) := BigEtaleSite.contains_ofSet _ (by simp)
  let : Nontrivial (T) := integralSignedCell_nontrivial s m a j
  have lfp : LocallyOfFinitePresentation (π) := integralSignedCellProjection_finitePresentation s a j h
  have ft : LocallyOfFiniteType (π) := inferInstance
  obtain ⟨two,unit⟩ := integralSignedCell_units s m a j
  obtain ⟨str,loc⟩ := finiteKummer_allDegreesStratification (u) (et) unit two Λ B src (B.obj _ mem) (π) C
  obtain ⟨N,cut⟩ := stratification_boundedComponent B mem str (fun q ↦ q.totalDegree)
  refine ⟨N,fun K _ θ P ↦ ?_⟩
  let φ := MvPolynomial.map (σ:=Fin p) θ
  have cap (q : base) : (φ q).totalDegree ≤ q.totalDegree :=
    Finset.sup_le (fun _ hj ↦ le_totalDegree (support_map_subset θ q hj))
  obtain ⟨a,d,nd,deg,hit⟩ := cut K p φ cap P
  refine ⟨d,nd,deg,principalCut_complexity d deg,fun V _ c inside Z t f sq i ↦ ?_⟩
  let v := B.inclusion.map (str.inclusion a)
  have := str.isImmersion a
  obtain ⟨l,fac⟩ := reduced_factorsThroughImmersion v (c ≫ sp φ) (by
    rintro _ ⟨y,rfl⟩
    exact hit (c y) (inside y).1 (inside y).2)
  let F := finiteKummerCoefficient (u) (et) Λ
  apply isFiniteTypeLocallyConstant_congr _ Λ (PhasePair.relativeCompactBaseChangeIso Λ C sq F i).symm
  change IsFiniteTypeLocallyConstant Λ _ ((etaleModuleInverseImage Λ (c ≫ sp φ)).obj _)
  rw [←fac]
  exact isFiniteTypeLocallyConstant_congr _ Λ (etaleModuleInverseImageCompObjIso Λ l v _).symm
    (Katz.finiteTypeLisse_inverseImage l Λ _ (loc a i))
end Cells

end DimensionGrowth.Fourier
