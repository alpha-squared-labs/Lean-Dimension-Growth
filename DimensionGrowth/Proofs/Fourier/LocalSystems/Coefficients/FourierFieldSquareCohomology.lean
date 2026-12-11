/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldCoordinateEquivalence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ThickeningInvariance

/-! Reflection of ordinary cohomological vanishing by the geometric Fourier square.
The bound is independent of the coefficient precision. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local instance (Λ : Type) [CommRing Λ] (X : Scheme.{0}) : HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafifyEtale X Λ
variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [Fintype k] (m : ℕ)
    {Λ : Type} [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase Ω m)))
    (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
local notation "P" => vectorBoundedConstructible Ω m Λ
local notation "A" => MvPolynomial (Fin m) Ω
local notation "V" => Spec (.of (A))
local notation "Sh" => EtaleModules.{0,0} Λ (V)
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (Sh) i
local notation "F" => fieldCoordinateFourier k Ω m Λ ψ B o j
local notation "v" => vectorNegation Ω m
local notation "O" => orientationTwist k Λ (A) jl m (𝟙_ (Sh))
include jl sum unit in
/-- Cohomology of the geometric Fourier square is vector negation of the
same cohomology sheaf tensored with the arithmetic orientation line. -/
def fieldCoordinateSquare_homologyIso (X : (P).FullSubcategory) (i : ℤ) :
    (H i).obj ((F).obj ((F).obj X.obj)) ≅ (etaleModuleDirectImage.{0,0} Λ (v)).obj
      (((H i).obj X.obj) ⊗ (O)) := by
  let T := tensorRight (O)
  let h := isExactTensorRight_of_isLocallyFreeEtaleModule (orientationTwist_locallyFree k Λ (A) jl unit m _ (isLocallyFreeEtaleModule_tensorUnit Λ (V)))
  have := h.1
  have := h.2.1
  have := h.2.2
  let D := etaleModuleDirectImage.{0,0} Λ (v)
  have : UniversalHomeomorphism (v) :=
    (universalHomeomorphism_iff_integral_universallyInjective_surjective (v)).mpr
      ⟨inferInstance,inferInstance,⟨(Scheme.homeoOfIso (asIso (v))).surjective⟩⟩
  have : D.IsEquivalence := isEquivalence_etaleModuleDirectImage_of_universalHomeomorphism.{0,0} Λ (v)
  let e := (fieldCoordinateSquare_orientationNatIso k Ω m ψ B o j jl sum unit).app X
  exact (H i).mapIso e ≪≫ (Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso D i).app _ ≪≫
      D.mapIso ((H i).mapIso ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusIso T).app X.obj) ≪≫
        (Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso T i).app X.obj)

include jl sum unit in
/-- Over Ω the Fourier square detects and preserves every ordinary
cohomological degree, for arbitrary bounded constructible complexes. -/
theorem fieldCoordinateSquare_vanishes_iff (X : (P).FullSubcategory) (i : ℤ) :
    IsZero ((H i).obj ((F).obj ((F).obj X.obj))) ↔ IsZero ((H i).obj X.obj) := by
  let T := tensorRight (O)
  let h := isExactTensorRight_of_isLocallyFreeEtaleModule (orientationTwist_locallyFree k Λ (A) jl unit m _ (isLocallyFreeEtaleModule_tensorUnit Λ (V)))
  have := h.1
  have := h.2.1
  have := h.2.2
  let D := etaleModuleDirectImage.{0,0} Λ (v)
  have : UniversalHomeomorphism (v) :=
    (universalHomeomorphism_iff_integral_universallyInjective_surjective (v)).mpr
      ⟨inferInstance,inferInstance,⟨(Scheme.homeoOfIso (asIso (v))).surjective⟩⟩
  have : D.IsEquivalence := isEquivalence_etaleModuleDirectImage_of_universalHomeomorphism.{0,0} Λ (v)
  let c := fieldCoordinateSquare_homologyIso k Ω m ψ B o j jl sum unit X i
  refine c.isZero_iff.trans ⟨fun hz ↦ ?_,fun hz ↦ D.map_isZero (T.map_isZero hz)⟩
  have tensorZero := (D.asEquivalence.inverse.map_isZero hz).of_iso (D.asEquivalence.unitIso.app _)
  obtain ⟨N,hN,⟨untwist⟩⟩ := orientation_inverse k Λ (A) jl unit m
  have := (isExactTensorRight_of_isLocallyFreeEtaleModule hN).1
  let undo : (T.obj ((H i).obj X.obj)) ⊗ N ≅ (H i).obj X.obj :=
    (α_ _ _ _) ≪≫ (Iso.refl _ ⊗ᵢ untwist) ≪≫ (ρ_ _)
  exact ((tensorRight N).map_isZero tensorZero).of_iso undo.symm

end DimensionGrowth.Fourier
