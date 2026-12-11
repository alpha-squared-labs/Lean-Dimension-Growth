/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinaryKummerCoefficients
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ChangeOfRings
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleExtRestriction

/-! The same cut on the parameter–phase space computes the signed compact
image with the actual unrestricted finite binary coefficient algebras. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
open Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph KummerSign EtaleLinearHom EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel moduleCat_hasLimitsOfSize SmallEtale.hasWeakSheafify_over_moduleCat_ring
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- For a geometric pullback of the integral sign, local constancy of compact
cohomology over the prime binary field implies local constancy after changing
to any finite algebra over it, in the latter coefficient category. -/
theorem finiteKummerCompact_lisse_of_binary {Λ A : Type} [CommRing Λ] [Finite Λ] [CommRing A]
    (ρ : ZMod 2 →+* Λ) (u : A) (et : Algebra.Etale A (Cover u)) {Z V : Scheme.{0}}
    (t : Z ⟶ Spec (.of A)) (f : Z ⟶ V) (J : CompactificationOf (Over.mk f)) (i : ℤ)
    (loc : IsFiniteTypeLocallyConstant (ZMod 2) V.smallEtaleTopology
      (PhasePair.relativeCompactCohomology (ZMod 2) f J
        ((etaleModuleInverseImage.{0,0} (ZMod 2) t).obj (finiteKummerCoefficient u et (ZMod 2))) i)) :
    IsFiniteTypeLocallyConstant Λ V.smallEtaleTopology
      (PhasePair.relativeCompactCohomology Λ f J
        ((etaleModuleInverseImage.{0,0} Λ t).obj (finiteKummerCoefficient u et Λ)) i) := by
  let F := (etaleModuleInverseImage.{0,0} Λ t).obj (finiteKummerCoefficient u et Λ)
  by_cases neg : i < 0
  · let K := (DerivedCategory.Plus.singleFunctor _ 0).obj F
    let D := (derivedLowerShriek.{0,0} f J Λ).obj K
    have : D.IsGE 0 := isGE_derivedLowerShriek_obj Λ f J K 0
    exact isFiniteTypeLocallyConstant_congr _ _ (DerivedCategory.Plus.isZero_homology_of_isGE D 0 i neg).isoZero.symm
      (isFiniteTypeLocallyConstant_zero _ _)
  obtain ⟨j,rfl⟩ : ∃ j : ℕ,(j:ℤ)=i := ⟨i.toNat,Int.toNat_of_nonneg (le_of_not_gt neg)⟩
  let M := (ModuleCat.uliftFunctor.{1,0} (ZMod 2)).obj ((ModuleCat.restrictScalars.{0} ρ).obj (ModuleCat.of Λ Λ))
  let C (T : Scheme.{0}) := (constantSheaf T.smallEtaleTopology (ModuleCat.{1} (ZMod 2))).obj M
  have small : Finite M := inferInstanceAs (Finite (ULift.{1} Λ))
  have free : IsLocallyFreeEtaleModule (ZMod 2) (C V) := by
    intro U
    obtain ⟨idx,W,g,cov,triv⟩ := isFiniteTypeLocallyConstant_constantSheaf V.smallEtaleTopology M
      ((ModuleCat.isFG_iff _).mpr Module.Finite.of_finite) U
    refine ⟨idx,W,g,cov,fun i ↦ ?_⟩
    obtain ⟨E,fg,e⟩ := triv i
    exact ⟨E,⟨inferInstance,(ModuleCat.isFG_iff _).mp fg⟩,e⟩
  let I := fun {X Y : Scheme.{0}} (a : X ⟶ Y) ↦ etaleModuleInverseImage.{0,0} (ZMod 2) a
  let F₂ := (I t).obj (finiteKummerCoefficient u et (ZMod 2))
  have flat : ρ.Flat := by
    let := ρ.toAlgebra
    exact inferInstanceAs (Module.Flat (ZMod 2) Λ)
  let e : (etaleModuleRestrictScalars ρ Z).obj F ≅ F₂ ⊗ (I f).obj (C V) :=
    ((etaleModuleInverseImageRestrictScalars ρ t).app (finiteKummerCoefficient u et Λ)).symm ≪≫
      (I t).mapIso (restrictedFiniteKummerIso ρ u et flat) ≪≫ (Functor.Monoidal.μIso (I t) _ _).symm ≪≫
      (Iso.refl _ ⊗ᵢ ((etaleModuleInverseImageConstantIso (ZMod 2) t).app M ≪≫
        ((etaleModuleInverseImageConstantIso (ZMod 2) f).app M).symm))
  let H := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} (ZMod 2) Z) 0 ⋙
    derivedLowerShriek.{0,0} f J (ZMod 2) ⋙ DerivedCategory.Plus.homologyFunctor _ (j:ℤ)
  apply finiteRestriction_reflectsLissity ρ
  exact isFiniteTypeLocallyConstant_congr _ _ (H.mapIso e.symm ≪≫
    (nonempty_homology_derivedLowerShriek_restrictScalars_iso ρ f J F j).some)
    (relativeCompactLisse_tensorOfBase _ f J F₂ (C V) free _ loc)

/-- The degree and the cut are independent of the finite binary algebra.
They therefore apply in each actual first character order, with no
restriction on its size or on the odd finite ground field. -/
theorem boundedPhase_uniformResidualPhaseProjectionCut (b : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n), A.bounded b → ringChar k ≠ 2 →
      ∃ (s : IntegralPatternFormat (signedGraphFormatBudget b)) (θ : IntegralPatternRing (p+n+2) _ s →+* Alg k),
        (∀ y : Vec (Alg k) (p+n+2), y ∈ jointSignedGraph A ↔
          ∃! a : {a // a ∈ s.2}, y ∈ principalEquationPoints (integralSignedCellIdeal s (p+n+2) a.val)
            (integralSignedCellDenominator s (p+n+2) a.val (integralSignedGraphWeightIndex p n)) θ) ∧
        ∀ P : PrimeSpectrum (Poly (Alg k) (p+1)), ∃ d : Poly (Alg k) (p+1),d ∉ P.asIdeal ∧ d.totalDegree ≤ N ∧
          complexity {z | eval z d ≠ 0} (p+1+(N+1)+1) ∧ ∀ a ∈ s.2,
            ∀ (Λ : Type) [CommRing Λ] [Finite Λ], (ZMod 2 →+* Λ) → integralPhaseProjectionSignedLisseOn p n s a Λ θ P d := by
  obtain ⟨N,cuts⟩ := boundedPhase_uniformKummerProjectionCut b 1 integralSignedGraphPhaseIndices (ZMod 2)
  refine ⟨N,fun k _ _ p n A size odd ↦ ?_⟩
  obtain ⟨s,θ,parts,all⟩ := cuts k p n A size odd
  refine ⟨s,θ,parts,fun P ↦ ?_⟩
  obtain ⟨d,nd,degree,cx,loc⟩ := all P
  refine ⟨d,nd,degree,cx,fun a ha Λ _ _ ρ ↦ integralPhaseProjectionSignedLisseOn_ofKummer p n s a Λ θ P d ?_⟩
  intro V _ c on Z t f sq i
  exact finiteKummerCompact_lisse_of_binary ρ _ _ t f _ i (loc a ha V c on Z t f sq i)

end DimensionGrowth.Fourier
