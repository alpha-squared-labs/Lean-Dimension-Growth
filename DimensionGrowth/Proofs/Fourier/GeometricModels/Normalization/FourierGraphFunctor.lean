/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierClosedSupportUnit
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierDiagonalFunctor
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierIteratedSquareFunctor
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierBoundedConstructible
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorInversion

/-! Functorial reduction of the finite Fourier square to compact integration along the antidiagonal. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.Blowup Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
variable (k : Type) [Field k] [Fintype k] (m : ℕ) {Λ : Type} [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "π" => fourierVectorBase k m
local notation "pair" => pullback (π) (π)
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)
local notation "iΔ" => vectorAntidiagonal k m
local notation "P" => MvPolynomial (Fin m) k
local notation "V" => Spec (.of (P))
local notation "var" => (MvPolynomial.X : Fin m → (P))
local notation "r" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : (P) →+* MvPolynomial (Fin m) (P)))
local notation "D" b => etaleModuleDerivedInverseImagePlus.{0,0} Λ b

local notation "P₀" => vectorBoundedConstructible k m Λ

/-- Closed restriction of the middle integral is invertible on the original
bounded constructible domain, naturally in every morphism of inputs. -/
def vectorMiddle_pushGraphFunctor
    (jo : CompactificationOf (Over.mk (vectorOuterProjection k m)))
    (jp : CompactificationOf (Over.mk (p₂)))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ)) :
    let H := (P₀).ι ⋙ (D (p₁)) ⋙ vectorMiddleIntegral k m Λ ψ B o jo
    H ⋙ derivedLowerShriek.{0,0} (p₂) jp Λ ≅ H ⋙ (D (iΔ)) ⋙
      derivedLowerShriek.{0,0} ((iΔ) ≫ (p₂)) (jp.restrictClosed (iΔ)) Λ := by
  let H := (P₀).ι ⋙ (D (p₁)) ⋙ vectorMiddleIntegral k m Λ ψ B o jo
  let u := Functor.whiskerLeft H (compactClosedRestriction Λ (iΔ) (p₂) jp)
  have component (M : (P₀).FullSubcategory) : IsIso (u.app M) := by
    obtain ⟨⟨⟨a,l⟩,⟨b,h⟩⟩,co⟩ := M.property
    let n := (b-a).toNat
    have lower : M.obj.IsGE a := (DerivedCategory.Plus.isGE_iff ..).mpr l
    have upper : M.obj.IsLE (a+n) := (DerivedCategory.Plus.isLE_iff ..).mpr fun q hq ↦ h q (by dsimp [n] at hq; omega)
    obtain ⟨lo,hi,c⟩ := inverseImage_boundedConstructible (p₁) M.obj a n lower upper (fun q _ _ ↦ co q)
    let U : (pair).Opens := ⟨(Set.range (iΔ).base)ᶜ,(iΔ).isClosedEmbedding.isClosed_range.isOpen_compl⟩
    exact compactClosedRestriction_isIso Λ (iΔ) (p₂) jp U.ι U.range_ι (H.obj M)
      (vectorMiddle_offGraph k m ψ B o jo sum unit _ a n lo hi c U.ι (fun x ↦ x.property))
  exact NatIso.ofComponents (fun M ↦ asIso (u.app M)) (fun f ↦ u.naturality f)

/-- The normalized square on bounded constructible complexes factors
naturally as compact affine-space integration, shifted and pushed by negation. -/
def normalizedVectorSquare_graphFunctor
    (j : CompactificationOf (Over.mk (π)))
    (jo : CompactificationOf (Over.mk (vectorOuterProjection k m)))
    (jp : CompactificationOf (Over.mk (p₂))) (jr : CompactificationOf (Over.mk (r)))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ)) :
    let F := normalizedVectorTransform k m Λ ψ B o j
    (P₀).ι ⋙ F ⋙ F ≅ (P₀).ι ⋙ (D (r)) ⋙ derivedLowerShriek.{0,0} (r) jr Λ ⋙
      derivedLowerShriek.{0,0} ((iΔ) ≫ (p₂)) (jp.restrictClosed (iΔ)) Λ ⋙ shiftFunctor _ (2*(m:ℤ)) := by
  let S := shiftFunctor (DerivedCategory.Plus (EtaleModules.{0,0} Λ (V))) (2*(m:ℤ))
  let G := derivedLowerShriek.{0,0} ((iΔ) ≫ (p₂)) (jp.restrictClosed (iΔ)) Λ
  let R := derivedLowerShriek.{0,0} (r) jr Λ
  let idPull : (D (𝟙 (V))) ≅ 𝟭 _ := Stacks.DerivedFunctor.mapDerivedCategoryPlusNatIso
    (etaleModuleInverseImageIdIso.{0,0} Λ (V)) ≪≫ Functor.mapDerivedCategoryPlusIdIso
  let cancel : (D (p₁)) ⋙ (D (iΔ)) ≅ 𝟭 _ :=
    (etaleModuleDerivedInverseImagePlusCompIsoAny Λ (iΔ) (p₁)).symm ≪≫
      eqToIso (by rw [vectorAntidiagonal_first]) ≪≫ idPull
  let diag := vectorMiddle_diagonalFunctor k m ψ B o jo jr (var)
  exact Functor.isoWhiskerLeft (P₀).ι (normalizedVectorSquare_iteratedFunctor k m Λ ψ B o j jo jp) ≪≫
    Functor.isoWhiskerRight (vectorMiddle_pushGraphFunctor k m ψ B o jo jp sum unit) S ≪≫
    Functor.isoWhiskerLeft (P₀).ι
      (Functor.isoWhiskerLeft (D (p₁)) (Functor.isoWhiskerRight diag (G ⋙ S)) ≪≫
        Functor.isoWhiskerRight cancel ((D (r)) ⋙ R ⋙ G ⋙ S))

end DimensionGrowth.Fourier
