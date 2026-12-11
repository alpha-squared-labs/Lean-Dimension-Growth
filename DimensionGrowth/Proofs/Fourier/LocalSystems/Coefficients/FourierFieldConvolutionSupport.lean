/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierClosedSupportUnit
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierDiagonalFunctor
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldConvolutionPhase
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierBoundedConstructible
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierGraphSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageFamilyVanishing

/-! Support and closed-graph reduction of the geometric convolution for arbitrary bounded constructible Ω-inputs. -/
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
variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [Fintype k] (m : ℕ) {Λ : Type} [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "π" => fourierVectorBase Ω m
local notation "pair" => pullback (π) (π)
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)
local notation "iΔ" => vectorAntidiagonal Ω m
local notation "Sh" => EtaleModules.{0,0} Λ (pair)
local notation "D" b => etaleModuleDerivedInverseImagePlus.{0,0} Λ b

local notation "P₀" => vectorBoundedConstructible Ω m Λ

/-- The middle integration in the normalized square restricts to the zero
complex at every geometric point off the antidiagonal. -/
theorem fieldVectorMiddle_geometricOff (j : CompactificationOf (Over.mk (vectorOuterProjection Ω m)))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
    (M : DerivedCategory.Plus (Sh)) (lo : ℤ) (n : ℕ) (lower : M.IsGE lo) (upper : M.IsLE (lo+n))
    (co : ∀ d, lo ≤ d → d ≤ lo+n → IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor (Sh) d).obj M))
    (y : GeometricPoint (pair))
    (off : vectorTestCoordinates Ω m (y.hom ≫ (p₁)) ≠ - vectorTestCoordinates Ω m (y.hom ≫ (p₂))) :
    IsZero ((etaleModuleDerivedInverseImagePlus.{0,0} Λ y.hom).obj ((fieldVectorMiddleIntegral k Ω m Λ ψ B o j).obj M)) := by
  let x := vectorTestCoordinates Ω m (y.hom ≫ (p₁))
  let z := vectorTestCoordinates Ω m (y.hom ≫ (p₂))
  let φ := (Spec.preimage (y.hom ≫ (p₁) ≫ (π))).hom
  let : Algebra Ω y.residueField := φ.toAlgebra
  have base : y.hom ≫ (p₁) ≫ (π) = Spec.algebraMap Ω y.residueField := (Spec.map_preimage _).symm
  let : Algebra k y.residueField := Algebra.compHom _ (algebraMap k Ω)
  have : IsScalarTower k Ω y.residueField := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have eq : vectorOuterPair Ω m x z = y.hom := vectorOuterPair_recover Ω m _ base
  obtain ⟨i,hi⟩ : ∃ i, x i + z i ≠ 0 := by
    by_contra! h
    exact off (funext fun i ↦ eq_neg_of_add_eq_zero_left (h i))
  have zero := fieldVectorConvolution_chartZero k Ω m Λ ψ B o x z i hi.isUnit sum unit j M lo n lower upper co
  rw [eq] at zero
  exact zero

/-- Every scheme mapping into the complement of the closed antidiagonal
has zero inverse image of the middle convolution. -/
theorem fieldVectorMiddle_offGraph (j : CompactificationOf (Over.mk (vectorOuterProjection Ω m)))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
    (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ (pair))) (lo : ℤ) (n : ℕ) (lower : M.IsGE lo) (upper : M.IsLE (lo+n))
    (co : ∀ d, lo ≤ d → d ≤ lo+n → IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (pair)) d).obj M))
    {X : Scheme.{0}} (h : X ⟶ (pair)) (off : ∀ a : X, h a ∉ Set.range (iΔ).base) :
    IsZero ((D h).obj ((fieldVectorMiddleIntegral k Ω m Λ ψ B o j).obj M)) := by
  apply isZero_of_forall_isZero_etaleModuleDerivedInverseImagePlus Λ
    (fun a : X ↦ (GeometricPoint.ofPoint X a).hom) (iUnion_range_geometricPoint_ofPoint X)
  intro a
  let z := GeometricPoint.ofPoint X a
  let y : GeometricPoint (pair) := { residueField := z.residueField, hom := z.hom ≫ h }
  have outside : vectorTestCoordinates Ω m (y.hom ≫ (p₁)) ≠ - vectorTestCoordinates Ω m (y.hom ≫ (p₂)) := by
    intro e
    let φ := (Spec.preimage (y.hom ≫ (p₁) ≫ (π))).hom
    let : Algebra Ω y.residueField := φ.toAlgebra
    have base : y.hom ≫ (p₁) ≫ (π) = Spec.algebraMap Ω y.residueField := (Spec.map_preimage _).symm
    obtain ⟨g,hg⟩ := vectorAntidiagonal_lift Ω m y.hom base e
    let u := IsLocalRing.closedPoint y.residueField
    exact off (z.hom u) ⟨g u,congrArg (fun v : Spec (.of y.residueField) ⟶ (pair) ↦ v u) hg⟩
  exact (fieldVectorMiddle_geometricOff k Ω m ψ B o j sum unit M lo n lower upper co y outside).of_iso
    ((etaleModuleDerivedInverseImagePlusCompIsoAny Λ z.hom h).app ((fieldVectorMiddleIntegral k Ω m Λ ψ B o j).obj M)).symm

/-- Closed restriction of the middle integral is invertible on the original
bounded constructible domain, naturally in every morphism of inputs. -/
def fieldVectorMiddle_pushGraphFunctor
    (jo : CompactificationOf (Over.mk (vectorOuterProjection Ω m)))
    (jp : CompactificationOf (Over.mk (p₂)))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ)) :
    let H := (P₀).ι ⋙ (D (p₁)) ⋙ fieldVectorMiddleIntegral k Ω m Λ ψ B o jo
    H ⋙ derivedLowerShriek.{0,0} (p₂) jp Λ ≅ H ⋙ (D (iΔ)) ⋙
      derivedLowerShriek.{0,0} ((iΔ) ≫ (p₂)) (jp.restrictClosed (iΔ)) Λ := by
  let H := (P₀).ι ⋙ (D (p₁)) ⋙ fieldVectorMiddleIntegral k Ω m Λ ψ B o jo
  let u := Functor.whiskerLeft H (compactClosedRestriction Λ (iΔ) (p₂) jp)
  have component (M : (P₀).FullSubcategory) : IsIso (u.app M) := by
    obtain ⟨⟨⟨a,l⟩,⟨b,h⟩⟩,co⟩ := M.property
    let n := (b-a).toNat
    have lower : M.obj.IsGE a := (DerivedCategory.Plus.isGE_iff ..).mpr l
    have upper : M.obj.IsLE (a+n) := (DerivedCategory.Plus.isLE_iff ..).mpr fun q hq ↦ h q (by dsimp [n] at hq; omega)
    obtain ⟨lo,hi,c⟩ := inverseImage_boundedConstructible (p₁) M.obj a n lower upper (fun q _ _ ↦ co q)
    let U : (pair).Opens := ⟨(Set.range (iΔ).base)ᶜ,(iΔ).isClosedEmbedding.isClosed_range.isOpen_compl⟩
    exact compactClosedRestriction_isIso Λ (iΔ) (p₂) jp U.ι U.range_ι (H.obj M)
      (fieldVectorMiddle_offGraph k Ω m ψ B o jo sum unit _ a n lo hi c U.ι (fun x ↦ x.property))
  exact NatIso.ofComponents (fun M ↦ asIso (u.app M)) (fun f ↦ u.naturality f)

end DimensionGrowth.Fourier
