/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierMiddleStalk
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierAntidiagonalGraph
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.HomologyGeometricFibres
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageFamilyVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.KernelSupport

/-! Localization of the actual middle convolution integral on the closed
antidiagonal graph, by checking its geometric fibres on the complement. -/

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
local notation "Sh" => EtaleModules.{0,0} Λ (pair)
local notation "D" b => etaleModuleDerivedInverseImagePlus.{0,0} Λ b


/-- Every scheme mapping into the complement of the closed antidiagonal
has zero inverse image of the middle convolution. -/
theorem vectorMiddle_offGraph (j : CompactificationOf (Over.mk (vectorOuterProjection k m)))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
    (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ (pair))) (lo : ℤ) (n : ℕ) (lower : M.IsGE lo) (upper : M.IsLE (lo+n))
    (co : ∀ d, lo ≤ d → d ≤ lo+n → IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (pair)) d).obj M))
    {X : Scheme.{0}} (h : X ⟶ (pair)) (off : ∀ a : X, h a ∉ Set.range (iΔ).base) :
    IsZero ((D h).obj ((vectorMiddleIntegral k m Λ ψ B o j).obj M)) := by
  apply isZero_of_forall_isZero_etaleModuleDerivedInverseImagePlus Λ
    (fun a : X ↦ (GeometricPoint.ofPoint X a).hom) (iUnion_range_geometricPoint_ofPoint X)
  intro a
  let z := GeometricPoint.ofPoint X a
  let y : GeometricPoint (pair) := { residueField := z.residueField, hom := z.hom ≫ h }
  have outside : vectorTestCoordinates k m (y.hom ≫ (p₁)) ≠ - vectorTestCoordinates k m (y.hom ≫ (p₂)) := by
    intro e
    let φ := (Spec.preimage (y.hom ≫ (p₁) ≫ (π))).hom
    let : Algebra k y.residueField := φ.toAlgebra
    have base : y.hom ≫ (p₁) ≫ (π) = Spec.algebraMap k y.residueField := (Spec.map_preimage _).symm
    obtain ⟨g,hg⟩ := vectorAntidiagonal_lift k m y.hom base e
    let u := IsLocalRing.closedPoint y.residueField
    exact off (z.hom u) ⟨g u,congrArg (fun v : Spec (.of y.residueField) ⟶ (pair) ↦ v u) hg⟩
  exact (vectorMiddle_geometricOff k m ψ B o j sum unit M lo n lower upper co y outside).of_iso
    ((etaleModuleDerivedInverseImagePlusCompIsoAny Λ z.hom h).app ((vectorMiddleIntegral k m Λ ψ B o j).obj M)).symm

/-- Any compact pushforward of the middle integral equals the compact
pushforward of its restriction to the actual antidiagonal closed graph. -/
theorem vectorMiddle_pushGraph (j : CompactificationOf (Over.mk (vectorOuterProjection k m)))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
    (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ (pair))) (lo : ℤ) (n : ℕ) (lower : M.IsGE lo) (upper : M.IsLE (lo+n))
    (co : ∀ d, lo ≤ d → d ≤ lo+n → IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (pair)) d).obj M))
    {Z : Scheme.{0}} (g : (pair) ⟶ Z) [QuasiCompact g] (c : CompactificationOf (Over.mk g)) :
    Nonempty ((derivedLowerShriek.{0,0} g c Λ).obj ((vectorMiddleIntegral k m Λ ψ B o j).obj M) ≅
      (derivedLowerShriek.{0,0} ((iΔ) ≫ g) (c.restrictClosed (iΔ)) Λ).obj ((D (iΔ)).obj ((vectorMiddleIntegral k m Λ ψ B o j).obj M))) := by
  let U : (pair).Opens := ⟨(Set.range (iΔ).base)ᶜ,(iΔ).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have image : Set.range U.ι.base = (Set.range (iΔ).base)ᶜ := U.range_ι
  have z := vectorMiddle_offGraph k m ψ B o j sum unit M lo n lower upper co U.ι (fun a ↦ a.property)
  let e := Stacks.DerivedFunctor.mapDerivedCategoryPlusNatIso (etaleModuleInverseImageRestrictionIso.{0,0} Λ U.ι)
  have zr := z.of_iso (e.app ((vectorMiddleIntegral k m Λ ψ B o j).obj M)).symm
  obtain ⟨a,b,d,tri⟩ := exists_distTriang_derivedLowerShriek_openClosed_plus Λ c U.ι (iΔ) image ((vectorMiddleIntegral k m Λ ψ B o j).obj M)
  have : IsIso b := (Pretriangulated.Triangle.isZero₁_iff_isIso₂ _ tri).mp
    ((derivedLowerShriek.{0,0} (U.ι ≫ g) (c.restrictOpen U.ι) Λ).map_isZero zr)
  exact ⟨asIso b⟩

end DimensionGrowth.Fourier
