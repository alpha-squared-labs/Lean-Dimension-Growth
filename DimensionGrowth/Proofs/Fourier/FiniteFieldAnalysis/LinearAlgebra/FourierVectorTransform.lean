/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineFourierKernel
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.IntegralTransform
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionExact

/-! The normalized integral Fourier transform on affine space. The kernel uses
the coordinate pairing on the actual fibre product with the dual affine space. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.Blowup Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
variable (k : Type) [Field k] (m : ℕ)
/-- The structure map of the coordinate affine space used for source and frequencies. -/
abbrev fourierVectorBase : Spec (.of (MvPolynomial (Fin m) k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin m) k)))

local notation "π" => fourierVectorBase k m
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)

/-- The morphism to the affine line given by the dot product of the two coordinate vectors. -/
@[expose] def fourierVectorPairing : pullback (π) (π) ⟶ Spec (.of (Polynomial k)) :=
  Scheme.toSpecΓ _ ≫ Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom
    (structureRingHom k ((p₁) ≫ (π))) (∑ i : Fin m,
      specHomRingHom (p₁) (MvPolynomial.X i) * specHomRingHom (p₂) (MvPolynomial.X i))))

/-- On any test scheme the kernel phase evaluates to the sum of the products of
the input coordinates and the frequencies. -/
theorem fourierVectorPairing_coordinate {Y : Scheme.{0}} (v : Y ⟶ pullback (π) (π)) :
    affineLineCoordinate k (v ≫ fourierVectorPairing k m) =
      ∑ i : Fin m, specHomRingHom (v ≫ (p₁)) (MvPolynomial.X i) *
        specHomRingHom (v ≫ (p₂)) (MvPolynomial.X i) := by
  unfold affineLineCoordinate
  rw [specHomRingHom_comp_apply]
  have h : specHomRingHom (fourierVectorPairing k m) = _ := specHomRingHom_toSpecΓ_comp_specMap _
  simp only [h,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,map_sum,map_mul,specHomRingHom_comp_apply]

variable (Λ : Type) [CommRing Λ] [Finite Λ] [Fintype k]
    (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "M₀" => EtaleModules.{0,0} Λ (Spec (.of (MvPolynomial (Fin m) k)))

/-- The pullback of the actual Artin–Schreier sheaf along the vector pairing. -/
@[expose] def fourierVectorKernel : EtaleModules.{0,0} Λ (pullback (π) (π)) :=
  (etaleModuleInverseImage.{0,0} Λ (fourierVectorPairing k m)).obj (affineLineArtinSchreierSheaf k Λ ψ B o)

theorem fourierVectorKernel_exact : IsExactTensorRight Λ (fourierVectorKernel k m Λ ψ B o) :=
  isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ _
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o))

variable (j : CompactificationOf (Over.mk (fourierVectorBase k m)))

/-- Compact pushforward along the frequency projection, with the input
pulled back along the source projection and tensored with the pairing kernel. -/
@[expose] def fourierVectorIntegral : DerivedCategory.Plus (M₀) ⥤ DerivedCategory.Plus (M₀) :=
  integralTransform Λ (fourierVectorBase k m) (fourierVectorBase k m) j (fourierVectorKernel k m Λ ψ B o)
    (fourierVectorKernel_exact k m Λ ψ B o)

/-- Normalize the vector Fourier–Deligne functor by the actual dimension. -/
@[expose] def normalizedVectorTransform : DerivedCategory.Plus (M₀) ⥤ DerivedCategory.Plus (M₀) :=
  fourierVectorIntegral k m Λ ψ B o j ⋙ shiftFunctor _ (m : ℤ)

/-- The dimension shift on the actual Fourier integral moves each ordinary
cohomology group from degree i+m to degree i. -/
def normalizedVectorCohomologyIso (X : DerivedCategory.Plus (M₀)) (i : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (M₀) i).obj ((normalizedVectorTransform k m Λ ψ B o j).obj X) ≅
      (DerivedCategory.Plus.homologyFunctor (M₀) ((m : ℤ) + i)).obj ((fourierVectorIntegral k m Λ ψ B o j).obj X) :=
  ((DerivedCategory.Plus.homologyFunctor (M₀) 0).shiftIso (m : ℤ) i ((m : ℤ) + i) rfl).app _

end DimensionGrowth.Fourier
