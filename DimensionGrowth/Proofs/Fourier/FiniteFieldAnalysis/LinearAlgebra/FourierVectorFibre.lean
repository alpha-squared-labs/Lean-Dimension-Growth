/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierFrequencyFibre
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SeparablyClosedFieldCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.RelativeAffineLineCompactSupport

/-! A geometric cohomology stalk of a single normalized vector Fourier
transform is compact cohomology with its linear character on the input space. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {m : ℕ} (w : Fin m → Ω)
local notation "V" R:arg => MvPolynomial (Fin m) R
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))
local notation "ev" => (MvPolynomial.aeval w : V k →ₐ[k] Ω)
local notation "point" => sp (ev)
local notation "ext" => MvPolynomial.mapAlgHom (σ := Fin m) (ev)
local notation "base" => MvPolynomial.mapAlgHom (σ := Fin m) (Algebra.ofId k Ω)
local notation "z" => blockVector_planeIso k m
local notation "π" => fourierVectorBase k m
local notation "πΩ" => fourierVectorBase Ω m
local notation "p₂" => pullback.snd (π) (π)
local notation "a" => (sp (ext)) ≫ (z).hom

/-- The fibre over a geometric frequency is affine input space over its
field, in the coordinates of the original vector fibre product. -/
theorem vectorFrequency_square : IsPullback (a) (πΩ) (p₂) (point) :=
  (frequencyFibre_square k (A := k) w).of_iso (Iso.refl _) (z) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp; rfl) (by simpa [blockProjection] using (blockVector_frequency k m).symm) (by simp)

variable [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "P" f:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "T" s:arg => affineFourierTwist k Λ ψ B o s
local notation "L" K:arg => (T (frequencyLinearForm w)).obj ((P (sp (base))).obj K)
local notation "Cpt" f:arg j:arg => derivedLowerShriek.{0,0} f j Λ
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor _ i
local notation "sq" => vectorFrequency_square k w
local notation "D" => DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of (V k))))
variable (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (jc : CompactificationOf (Over.mk (fourierVectorBase Ω m)))
local notation "J" => j.baseChange (IsPullback.of_hasPullback (π) (π))
local notation "F" => normalizedVectorTransform k m Λ ψ B o j
local notation "U" => fourierVectorIntegral k m Λ ψ B o j

/-- Evaluating the unshifted integral gives the compact pushforward of the
specialized input for any compactification of the affine input space. -/
def vectorFrequency_integral (K : D) :
    (P (point)).obj ((U).obj K) ≅ (Cpt (πΩ) jc).obj (L K) := by
  let M := fourierVectorIntegrand k m Λ ψ B o K
  let c := (J).baseChange (sq)
  let kernel := (etaleModuleDerivedInverseImagePlusCompIsoAny Λ (sp (ext)) (z).hom).app M ≪≫
    (P (sp (ext))).mapIso (blockVector_integrandIso k m Λ ψ B o K) ≪≫
    frequencyFibre_integrand k (A := k) w Λ ψ B o K
  have : LocallyOfFiniteType (πΩ) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  let change := isoOfIsTorsionPlusι (derivedLowerShriekCompactificationIso (πΩ) c jc Λ)
  exact (isoOfIsTorsionPlusι (derivedLowerShriekBaseChangeIso Λ (sq) (J))).app M ≪≫
    (Cpt (πΩ) c).mapIso kernel ≪≫ change.app _

/-- At a separably closed frequency the signed degree i stalk is the
degree m+i compact cohomology module of the specialized Fourier phase. -/
def vectorFrequency_stalk [IsSepClosed Ω] (K : D) (i : ℤ) :
    (etaleModuleGlobalSections.{0,0} Λ (Spec (.of Ω))).obj ((I (point)).obj ((H i).obj ((F).obj K))) ≅
      (H ((m:ℤ)+i)).obj ((compactlySupportedCohomology.{0,0} Ω (πΩ) jc Λ).obj (L K)) := by
  let Γ := etaleModuleGlobalSections.{0,0} Λ (Spec (.of Ω))
  let n := (m:ℤ) + i
  let e := (I (point)).mapIso (normalizedVectorCohomologyIso k m Λ ψ B o j K i) ≪≫
    etaleModuleInverseImageHomologyIso Λ (point) ((U).obj K) n ≪≫
    (H n).mapIso (vectorFrequency_integral k w Λ ψ B o j jc K)
  exact Γ.mapIso e ≪≫ (etaleModuleDerivedGlobalSectionsHomologyIsoOfIsSepClosed Ω Λ _ n).symm

end DimensionGrowth.Fourier
