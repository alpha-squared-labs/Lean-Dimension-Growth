/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.FermatCoordinateProjection

/-! Local constancy and linear cancellation for a separated coordinate. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Polynomial
open Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.PhasePair
attribute [local instance] Sheaf.monoidalCategory Sheaf.braidedCategory isMonoidal_W_etaleModules
  HasDerivedCategory.standard hasSheafify_etaleModules_fourierKernel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "f" => affineLineStructureMap k

/-- Compact cohomology of a constructible sheaf on the arithmetic line
is a locally constant sheaf of finite type on the field. -/
theorem lineCompactLocallyConstant (j : CompactificationOf (Over.mk (f)))
    (G : EtaleModules.{0,0} Λ (Spec (.of k[X]))) (hG : IsConstructibleEtaleModule Λ G) (i : ℤ) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ (Spec (.of k)).smallEtaleTopology
      (relativeCompactCohomology Λ (f) j G i) := by
  have : IsNoetherianRing Λ := inferInstance
  have : LocallyOfFiniteType (f) := locallyOfFiniteType_specPolynomial k
  have : LocallyOfFinitePresentation (f) := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 ‹_›
  let B := BigEtaleSite.ofSet ({Spec (.of k[X]), Spec (.of k)} : Set Scheme.{0})
  have hX : B.Contains (Spec (.of k[X])) := BigEtaleSite.contains_ofSet _ (by simp)
  have hY : B.Contains (Spec (.of k)) := BigEtaleSite.contains_ofSet _ (by simp)
  have : CompactSpace (B.obj _ hY).obj := inferInstanceAs (CompactSpace (Spec (.of k)))
  have : QuasiSeparatedSpace (B.obj _ hY).obj := inferInstanceAs (QuasiSeparatedSpace (Spec (.of k)))
  have input := (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B hX G).1 hG
  have out := (isConstructibleEtaleModule_homology_derivedLowerShriek_of_isConstructible B
    (X := B.obj _ hX) (Y := B.obj _ hY) (f) j Λ).1 ((DerivedCategory.Plus.singleFunctor _ 0).obj G)
    (fun q ↦ ⟨isConstructibleEtaleModule_homology_singleFunctor input q, isTorsionEtaleModule_of_finite Λ _ _⟩) i
  exact isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule_specField Λ k
    ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B hY _).2 out)

variable [Fintype k] (m : ℕ) (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
local notation "A" n:arg => MvPolynomial (Fin n) k
local notation "hA" n:arg => schemeSizeBelow_spec_mvPolynomial k B (Fin n)
local notation "π" => coordinateSpec k (tailCoordinates k m)
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap k (A m)))

/-- For arbitrary finite coefficients all cohomology sheaves of this
projection are locally constant of finite type on the whole affine base. -/
theorem separatedCoordinateCompactLisse (x : GeometricPoint (Spec (.of (A (m+1)))))
    (y : GeometricPoint (Spec (.of (A m)))) (j : CompactificationOf (Over.mk (f)))
    (P : k[X]) (Q : A m) (i : ℤ) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ (Spec (.of (A m))).smallEtaleTopology
      (relativeCompactCohomology Λ π (j.baseChange (affineCoordinateSquare k m))
        (phaseLevelSheaf Λ ψ B (hA (m+1)) x (firstCoordinate k m P + tailCoordinates k m Q)) i) := by
  have hQ := isLocallyFreeEtaleModule_artinSchreierLevelSheaf k _ Q Λ ψ B (hA m) y
    (ArtinSchreierTwist.SchemeMonodromy.fibreLift (k := k) Q y)
  have hP := isLocallyFreeEtaleModule_artinSchreierLevelSheaf k _ P Λ ψ B
    (schemeSizeBelow_spec_polynomial k B) (affineLineOrigin k)
    (ArtinSchreierTwist.SchemeMonodromy.fibreLift (k := k) P (affineLineOrigin k))
  have hG := isLocallyConstantWith_inverseImage Λ (ModuleCat.isFG Λ) (g)
    (lineCompactLocallyConstant k Λ j _ (isConstructibleEtaleModule_of_isLocallyFreeEtaleModule Λ hP) i)
  refine Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_congr _ Λ
    (separatedCoordinateCompactIso k m Λ ψ B x y j P Q i).symm fun U ↦ ?_
  obtain ⟨I, V, a, cov, ht⟩ := isLocallyConstantWith_tensor Λ (fun E ↦ ModuleCat.isFG Λ E)
    (fun E ↦ Module.Free Λ E ∧ Module.Finite Λ E) hG hQ U
  refine ⟨I, V, a, cov, fun t ↦ ?_⟩
  obtain ⟨_, ⟨E, F, hE, hF, rfl⟩, e⟩ := ht t
  refine ⟨E ⊗ F, (ModuleCat.isFG_iff _).2 ?_, e⟩
  have := (ModuleCat.isFG_iff E).1 hE
  have := hF.2
  exact inferInstanceAs (Module.Finite Λ (TensorProduct Λ E F))

/-- A linear first variable annihilates the entire compact pushforward,
for any polynomial in the remaining variables. -/
theorem linearCoordinateCompactZero (x : GeometricPoint (Spec (.of (A (m+1)))))
    (y : GeometricPoint (Spec (.of (A m)))) (j : CompactificationOf (Over.mk (f)))
    (Q : A m) (hψ : ∑ a : k, ψ a = 0) (hq : IsUnit (Fintype.card k : Λ)) :
    IsZero ((derivedLowerShriek.{0,0} π (j.baseChange (affineCoordinateSquare k m)) Λ).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        (phaseLevelSheaf Λ ψ B (hA (m+1)) x (MvPolynomial.X 0 + tailCoordinates k m Q)))) := by
  have : IsNoetherianRing Λ := inferInstance
  have hQ := isLocallyFreeEtaleModule_artinSchreierLevelSheaf k _ Q Λ ψ B (hA m) y
    (ArtinSchreierTwist.SchemeMonodromy.fibreLift (k := k) Q y)
  let e := separatedCoordinateSheafIso k m Λ ψ B x y (X : k[X]) Q
  have hz := isZero_derivedLowerShriek_inverseImage_tensor_affineLineArtinSchreierSheaf k Λ ψ B
    (ArtinSchreierTwist.SchemeMonodromy.fibreLift (k := k) (X : k[X]) (affineLineOrigin k))
    hψ hq j (g) (affineCoordinateSquare k m) _
    (finite_globalSections_inverseImage_of_isConstructible Λ
      (isConstructibleEtaleModule_of_isLocallyFreeEtaleModule Λ hQ))
  let R := derivedLowerShriek.{0,0} π (j.baseChange (affineCoordinateSquare k m)) Λ
  let D := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ (Spec (.of (A (m+1))))) 0
  simpa only [firstCoordinate, aeval_X] using
    hz.of_iso (R.mapIso (D.mapIso ((β_ _ _) ≪≫ e))).symm

/-- Over the field, a free linear coordinate kills compact cohomology
in every degree, on any compactification of the affine space. -/
theorem linearPhaseCompactZero (x : GeometricPoint (Spec (.of (A (m+1))))) (Q : A m)
    (hψ : ∑ a : k, ψ a = 0) (hq : IsUnit (Fintype.card k : Λ))
    (j : CompactificationOf (Over.mk (Spec.algebraMap k (A (m+1))))) :
    IsZero ((derivedLowerShriek.{0,0} (Spec.algebraMap k (A (m+1))) j Λ).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        (phaseLevelSheaf Λ ψ B (hA (m+1)) x (MvPolynomial.X 0 + tailCoordinates k m Q)))) := by
  have eq : π ≫ (g) = Spec.algebraMap k (A (m+1)) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ (tailCoordinates k m).commutes a))
  have : LocallyOfFiniteType (f) := locallyOfFiniteType_specPolynomial k
  have : LocallyOfFiniteType π := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
    (affineCoordinateSquare k m) inferInstance
  have : LocallyOfFiniteType (g) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  let jf : CompactificationOf (Over.mk (f)) := IsCofiltered.nonempty.some
  let jg : CompactificationOf (Over.mk (g)) := IsCofiltered.nonempty.some
  have h := linearCoordinateCompactZero k Λ m ψ B x (x.map π) jf Q hψ hq
  revert j
  rw [← eq]
  intro j
  exact (Functor.map_isZero (derivedLowerShriek.{0,0} (g) jg Λ) h).of_iso
    ((derivedLowerShriekCompIso Λ π (g) (jf.baseChange (affineCoordinateSquare k m)) jg j).app
      ⟨_, isTorsionPlus_of_finite Λ _ _⟩)

end DimensionGrowth.PhasePair
