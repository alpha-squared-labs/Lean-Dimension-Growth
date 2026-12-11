/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierPivotComplex
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionKernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformConstructible

/-! Relative compact integration of an affine-linear phase with an invertible
coefficient, with bounded constructible inputs on the given parameter scheme. -/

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
variable {k Λ : Type} [Field k] [Fintype k] [CommRing Λ] [Finite Λ]
    (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
variable {X W Z : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace W] [QuasiSeparatedSpace W] [CompactSpace Z] [QuasiSeparatedSpace Z]
    (π : W ⟶ Spec (.of k)) (s : X ⟶ Spec (.of (Polynomial k))) (p : X ⟶ W)
    (sq : IsPullback s p (affineLineStructureMap k) π) (g : W ⟶ Z) [IsSeparated g] [LocallyOfFiniteType g]
local notation "L" => (etaleModuleInverseImage.{0,0} Λ s).obj (affineLineArtinSchreierSheaf k Λ ψ B o)
local notation "Sh" => EtaleModules.{0,0} Λ Z

include sq in
/-- A Cartesian Fourier coordinate kills the composite compact integral with bounded
parameter cohomology of finite geometric stalks, on any chosen compactification. -/
theorem pivotIntegral_compositeOfFiniteStalks (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
    (j : CompactificationOf (Over.mk (p ≫ g))) (M : DerivedCategory.Plus (Sh))
    (a : ℤ) (n : ℕ) (lo : M.IsGE a) (hi : M.IsLE (a+n))
    (fib : ∀ q, a ≤ q → q ≤ a+n → ∀ (K : Type) [Field K] [IsAlgClosed K]
        (v : Spec (.of K) ⟶ Z), Finite ((etaleModuleGlobalSections.{0,0} Λ (Spec (.of K))).obj
          ((etaleModuleInverseImage.{0,0} Λ v).obj ((DerivedCategory.Plus.homologyFunctor (Sh) q).obj M)))) :
    IsZero ((derivedLowerShriek.{0,0} (p ≫ g) j Λ).obj
      ((etaleModuleDerivedTensorRight Λ (L) (pivotExact ψ B o s)).obj
        ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (p ≫ g)).obj M))) := by
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  have : LocallyOfFiniteType p := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq inferInstance
  have : IsSeparated p := MorphismProperty.of_isPullback (P := @IsSeparated) sq inferInstance
  have : QuasiCompact g := quasiCompact_of_compactSpace g
  let jl : CompactificationOf (Over.mk (affineLineStructureMap k)) := IsCofiltered.nonempty.some
  let jg : CompactificationOf (Over.mk g) := IsCofiltered.nonempty.some
  let V := etaleModuleInverseImage.{0,0} Λ (p ≫ g)
  let T := MonoidalCategory.tensorRight (L)
  have he := pivotExact ψ B o s
  have := he.1
  have := he.2.1
  have := he.2.2
  let H := derivedLowerShriek.{0,0} (p ≫ g) j Λ
  let F := V.mapDerivedCategoryPlus ⋙ T.mapDerivedCategoryPlus ⋙ H
  change IsZero (F.obj M)
  apply zero_onBoundedOfSingles F M a n lo hi
  intro q l h
  let G := (DerivedCategory.Plus.homologyFunctor (Sh) q).obj M
  let I := etaleModuleInverseImage.{0,0} Λ p
  let J := etaleModuleInverseImage.{0,0} Λ g
  let D := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ X) 0
  let e := T.mapDerivedCategoryPlus.mapIso ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle V 0).app G) ≪≫
    (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle T 0).app (V.obj G) ≪≫
    D.mapIso (T.mapIso ((etaleModuleInverseImageCompIso Λ p g).app G))
  have fibres : ∀ (K : Type) [Field K] [IsAlgClosed K] (v : Spec (.of K) ⟶ W),
      Finite ((etaleModuleGlobalSections.{0,0} Λ (Spec (.of K))).obj
        ((etaleModuleInverseImage.{0,0} Λ v).obj (J.obj G))) := by
    intro K _ _ v
    have := fib q l h K (v ≫ g)
    exact Finite.of_equiv _ ((etaleModuleGlobalSections.{0,0} Λ (Spec (.of K))).mapIso
      ((etaleModuleInverseImageCompIso Λ v g).app G)).toLinearEquiv.toEquiv
  have z := isZero_derivedLowerShriek_inverseImage_tensor_affineLineArtinSchreierSheaf
    k Λ ψ B o sum unit jl π sq (J.obj G) fibres
  have v := (derivedLowerShriek.{0,0} g jg Λ).map_isZero z
  exact v.of_iso (H.mapIso e ≪≫ (isoOfIsTorsionPlusι (derivedLowerShriekCompIso Λ p g (jl.baseChange sq) jg j)).app _)

include sq in
/-- Vanishing in a Cartesian Fourier coordinate implies vanishing of the
whole relative integral along the composite, on any chosen compactification. -/
theorem pivotIntegral_composite (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
    (j : CompactificationOf (Over.mk (p ≫ g))) (M : DerivedCategory.Plus (Sh))
    (a : ℤ) (n : ℕ) (lo : M.IsGE a) (hi : M.IsLE (a+n))
    (co : ∀ q, a ≤ q → q ≤ a+n → IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor (Sh) q).obj M)) :
    IsZero ((derivedLowerShriek.{0,0} (p ≫ g) j Λ).obj
      ((etaleModuleDerivedTensorRight Λ (L) (pivotExact ψ B o s)).obj
        ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (p ≫ g)).obj M))) :=
  pivotIntegral_compositeOfFiniteStalks ψ B o π s p sq g sum unit j M a n lo hi
    (fun q l h ↦ finite_globalSections_inverseImage_of_isConstructible Λ (co q l h))

section Affine
variable {A : Type} [CommRing A] [Algebra k A] {m : ℕ}
    (v : Fin m → A) (c : A) (i : Fin m)
local notation "P" => (∑ j : Fin m, MvPolynomial.X j * MvPolynomial.C (v j)) + MvPolynomial.C c
local notation "W₀" => MvPolynomial {j : Fin m // j ≠ i} A
local notation "X₀" => Spec (.of (Poly A m))
local notation "Z₀" => Spec (.of A)
local notation "r₀" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* Poly A m))
local notation "s₀" => Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (P)).toRingHom)
local notation "L₀" => (etaleModuleInverseImage.{0,0} Λ (s₀)).obj (affineLineArtinSchreierSheaf k Λ ψ B o)
local notation "C₀" => EtaleModules.{0,0} Λ (Z₀)

/-- Relative vanishing along the full affine vector space on any unit-slope
chart and any prescribed compactification. It suffices that the bounded parameter
cohomology have finite geometric stalks. -/
theorem vectorPhase_relativeZeroOfFiniteStalks (unitSlope : IsUnit (v i))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
    (j : CompactificationOf (Over.mk (r₀))) (M : DerivedCategory.Plus (C₀))
    (a : ℤ) (n : ℕ) (lo : M.IsGE a) (hi : M.IsLE (a+n))
    (fib : ∀ q, a ≤ q → q ≤ a+n → ∀ (K : Type) [Field K] [IsAlgClosed K]
        (v : Spec (.of K) ⟶ (Z₀)), Finite ((etaleModuleGlobalSections.{0,0} Λ (Spec (.of K))).obj
          ((etaleModuleInverseImage.{0,0} Λ v).obj ((DerivedCategory.Plus.homologyFunctor (C₀) q).obj M)))) :
    IsZero ((derivedLowerShriek.{0,0} (r₀) j Λ).obj
      ((etaleModuleDerivedTensorRight Λ (L₀) (pivotExact ψ B o (s₀))).obj
        ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (r₀)).obj M))) := by
  let g := Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* (W₀)))
  have : LocallyOfFiniteType g := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨p,sq,h⟩ := vectorPhase_lineOver (k := k) v c i unitSlope
  have van (r : (X₀) ⟶ (Z₀)) (hr : r = p ≫ g) (jc : CompactificationOf (Over.mk r)) :
      IsZero ((derivedLowerShriek.{0,0} r jc Λ).obj
        ((etaleModuleDerivedTensorRight Λ (L₀) (pivotExact ψ B o (s₀))).obj
          ((etaleModuleDerivedInverseImagePlus.{0,0} Λ r).obj M))) := by
    subst r
    exact pivotIntegral_compositeOfFiniteStalks ψ B o (Spec.algebraMap k (W₀)) (s₀) p sq g sum unit jc M a n lo hi fib
  exact van _ h.symm j

/-- Relative vanishing along the full affine vector space on any unit-slope
chart and any prescribed compactification. All bounded constructible complexes
on the affine base are allowed as parameter coefficients. -/
theorem vectorPhase_relativeZero (unitSlope : IsUnit (v i))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
    (j : CompactificationOf (Over.mk (r₀))) (M : DerivedCategory.Plus (C₀))
    (a : ℤ) (n : ℕ) (lo : M.IsGE a) (hi : M.IsLE (a+n))
    (co : ∀ q, a ≤ q → q ≤ a+n → IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor (C₀) q).obj M)) :
    IsZero ((derivedLowerShriek.{0,0} (r₀) j Λ).obj
      ((etaleModuleDerivedTensorRight Λ (L₀) (pivotExact ψ B o (s₀))).obj
        ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (r₀)).obj M))) :=
  vectorPhase_relativeZeroOfFiniteStalks ψ B o v c i unitSlope sum unit j M a n lo hi
    (fun q l h ↦ finite_globalSections_inverseImage_of_isConstructible Λ (co q l h))

end Affine
end DimensionGrowth.Fourier
