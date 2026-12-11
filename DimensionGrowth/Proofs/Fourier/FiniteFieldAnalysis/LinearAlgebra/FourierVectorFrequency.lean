/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierFrequencyStalk
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorTransform

/-! The actual geometric stalk of the normalized Fourier integral on affine m-space. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.Blowup Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ] [Fintype k]
    (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "π" => fourierVectorBase k m
local notation "V₀" => Spec (.of (MvPolynomial (Fin m) k))
local notation "M₀" => EtaleModules.{0,0} Λ (V₀)
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)

instance fourierVectorBase_locallyOfFiniteType : LocallyOfFiniteType (fourierVectorBase k m) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

/-- The geometric fibre of the frequency projection is the original
coordinate affine space after extending scalars to the geometric point. -/
def fourierFrequencyFibreIso (y : GeometricPoint (V₀)) :
    pullback (p₂) y.hom ≅ pullback (π) (y.hom ≫ (π)) :=
  pullbackLeftPullbackSndIso (π) (π) y.hom

omit [Fintype k] in
/-- The restriction of the kernel phase at a frequency y is the linear
polynomial with coefficients given by the coordinates of y. This identity
holds after pullback to every test scheme over the geometric fibre. -/
theorem fourierFrequencyPhase_coordinate (y : GeometricPoint (V₀)) {Z : Scheme.{0}}
    (u : Z ⟶ pullback (p₂) y.hom) :
    affineLineCoordinate k ((u ≫ pullback.fst (p₂) y.hom) ≫ fourierVectorPairing k m) =
      ∑ i : Fin m,
        specHomRingHom (u ≫ (fourierFrequencyFibreIso k m y).hom ≫ pullback.fst (π) (y.hom ≫ (π)))
            (MvPolynomial.X i) *
          (u ≫ pullback.snd (p₂) y.hom).appTop.hom (specHomRingHom y.hom (MvPolynomial.X i)) := by
  rw [fourierVectorPairing_coordinate]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  · rw [fourierFrequencyFibreIso, pullbackLeftPullbackSndIso_hom_fst, Category.assoc]
  · rw [← specHomRingHom_comp_apply, Category.assoc, pullback.condition, Category.assoc]

/-- The derived pullback of the input on the product, tensored with
the Artin–Schreier sheaf of the bilinear coordinate pairing. -/
abbrev fourierVectorIntegrand (M : DerivedCategory.Plus (M₀)) :=
  (etaleModuleDerivedTensorRight Λ (fourierVectorKernel k m Λ ψ B o)
    (fourierVectorKernel_exact k m Λ ψ B o)).obj ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (p₁)).obj M)

/-- At every geometric frequency the stalk is the compact cohomology
of its geometric fibre with the restricted Fourier integrand, shifted by m. -/
def normalizedVectorFrequencyStalk (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (M : DerivedCategory.Plus (M₀)) (y : GeometricPoint (V₀)) :
    (etaleModuleDerivedStalk.{0,0} Λ y).obj (((normalizedVectorTransform k m Λ ψ B o j).obj M).obj) ≅
      ((compactlySupportedCohomologyUnbounded.{0,0} y.residueField (pullback.snd (p₂) y.hom)
        ((j.baseChange (IsPullback.of_hasPullback (π) (π))).baseChange (IsPullback.of_hasPullback (p₂) y.hom)) Λ).obj
          ((etaleModuleRingDerivedInverseImage.{0,0} Λ (pullback.fst (p₂) y.hom)).obj
            (fourierVectorIntegrand k m Λ ψ B o M).obj))⟦(m : ℤ)⟧ :=
  (etaleModuleDerivedStalk.{0,0} Λ y).mapIso
    ((DerivedCategory.Plus.ι.commShiftIso (m : ℤ)).app ((fourierVectorIntegral k m Λ ψ B o j).obj M)) ≪≫
      normalizedCompactFrequencyStalk Λ (p₂) (j.baseChange (IsPullback.of_hasPullback (π) (π)))
        (fourierVectorIntegrand k m Λ ψ B o M) y (m : ℤ)

/-- Tensoring with an exact sheaf commutes with cohomological shift on D⁺. -/
@[instance_reducible] private def tensorCommShift {X : Scheme.{0}} (L : EtaleModules.{0,0} Λ X)
    (h : IsExactTensorRight.{0} Λ L) : (etaleModuleDerivedTensorRight.{0} Λ L h).CommShift ℤ := by
  have := h.1
  have := h.2.1
  have := h.2.2
  unfold etaleModuleDerivedTensorRight
  infer_instance

attribute [local instance] tensorCommShift

/-- The unshifted Fourier integral commutes with cohomological shift. -/
@[instance_reducible] def fourierVectorIntegralCommShift (j : CompactificationOf (Over.mk (fourierVectorBase k m))) :
    (fourierVectorIntegral k m Λ ψ B o j).CommShift ℤ := by
  unfold fourierVectorIntegral integralTransform
  infer_instance

attribute [local instance] fourierVectorIntegralCommShift
  Functor.commShiftRightDerivedFunctorPlus Functor.isTriangulated_rightDerivedFunctorPlus

local instance (X : Scheme.{0}) : HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) :=
  hasSheafifyEtale X Λ

/-- The integral with the vector pairing takes distinguished triangles to distinguished triangles. -/
theorem fourierVectorIntegralTriangulated (j : CompactificationOf (Over.mk (fourierVectorBase k m))) :
    (fourierVectorIntegral k m Λ ψ B o j).IsTriangulated := by
  have h := fourierVectorKernel_exact k m Λ ψ B o
  have := h.1
  have := h.2.1
  have := h.2.2
  exact inferInstanceAs ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (pullback.fst (π) (π)) ⋙
    (MonoidalCategory.tensorRight (fourierVectorKernel k m Λ ψ B o)).mapDerivedCategoryPlus ⋙
      derivedLowerShriek.{0,0} (pullback.snd (π) (π)) (j.baseChange (IsPullback.of_hasPullback (π) (π))) Λ).IsTriangulated)


/-- At a geometric frequency the degree i−m−e of the normalized transform
of M[e] is precisely degree i of the unshifted compact fibre. -/
def normalizedVectorFrequencyDegree (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (M : DerivedCategory.Plus (M₀)) (y : GeometricPoint (V₀)) (i e : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{1} Λ) (i-(m:ℤ)-e)).obj
        ((etaleModuleDerivedStalk.{0,0} Λ y).obj (((normalizedVectorTransform k m Λ ψ B o j).obj (M⟦e⟧)).obj)) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{1} Λ) i).obj
        ((compactlySupportedCohomologyUnbounded.{0,0} y.residueField (pullback.snd (p₂) y.hom)
          ((j.baseChange (IsPullback.of_hasPullback (π) (π))).baseChange (IsPullback.of_hasPullback (p₂) y.hom)) Λ).obj
            ((etaleModuleRingDerivedInverseImage.{0,0} Λ (pullback.fst (p₂) y.hom)).obj
              (fourierVectorIntegrand k m Λ ψ B o M).obj)) := by
  let F := fourierVectorIntegral k m Λ ψ B o j
  let S := DerivedCategory.Plus.ι ⋙ etaleModuleDerivedStalk.{0,0} Λ y
  let H := DerivedCategory.homologyFunctor (ModuleCat.{1} Λ) (i-(m:ℤ)-e)
  let s := normalizedVectorFrequencyStalk k m Λ ψ B o j M y
  exact H.mapIso (S.mapIso ((shiftFunctor _ (m : ℤ)).mapIso ((F.commShiftIso e).app M) ≪≫
      shiftComm (F.obj M) e (m : ℤ)) ≪≫ (S.commShiftIso e).app _ ≪≫ (shiftFunctor _ e).mapIso s ≪≫
      ((shiftFunctorAdd' _ (m : ℤ) e (m+e) rfl).app _).symm) ≪≫
    ((DerivedCategory.homologyFunctor (ModuleCat.{1} Λ) 0).shiftIso ((m : ℤ)+e) (i-(m:ℤ)-e) i (by omega)).app _

end DimensionGrowth.Fourier
