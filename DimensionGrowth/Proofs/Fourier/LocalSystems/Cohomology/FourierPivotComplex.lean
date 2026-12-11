/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorUnitChart
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformConstructible
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositeDegreeVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.Boundedness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionKernel
import StacksFrontier.Homology.DerivedCategory.IsZero

/-! Vanishing in the pivot direction for every bounded constructible
parameter complex and the given finite Fourier character. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory
  Stacks.ArtinSchreier Stacks.Blowup Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
variable {Λ : Type} [CommRing Λ] [Finite Λ] {W Z : Scheme.{0}}
local notation "Sh" => EtaleModules.{0,0} Λ W
local notation "Sh'" => EtaleModules.{0,0} Λ Z

omit [Finite Λ] in
/-- For a triangulated functor between bounded-below étale derived categories,
vanishing on the cohomology sheaves implies vanishing on the bounded complex. -/
theorem zero_onBoundedOfSingles (F : DerivedCategory.Plus (Sh) ⥤ DerivedCategory.Plus (Sh'))
    [F.CommShift ℤ] [F.IsTriangulated] (X : DerivedCategory.Plus (Sh)) (a : ℤ) (n : ℕ)
    (lo : X.IsGE a) (hi : X.IsLE (a+n))
    (singles : ∀ q, a ≤ q → q ≤ a+n → IsZero (F.obj ((DerivedCategory.Plus.singleFunctor (Sh) 0).obj
      ((DerivedCategory.Plus.homologyFunctor (Sh) q).obj X)))) : IsZero (F.obj X) := by
  let G := F ⋙ DerivedCategory.Plus.ι
  have z : IsZero (F.obj X).obj := (DerivedCategory.isZero_iff_forall_isZero_homology _).mpr (by
    intro i
    apply Stacks.CompositeDegreeVanishing.isZero_homology_map_obj_of_bounded G i a n X lo hi
    intro q l h
    let M := (DerivedCategory.Plus.homologyFunctor (Sh) q).obj X
    let e := (((DerivedCategory.Plus.singleFunctors (Sh)).shiftIso (-q) q 0 (by omega)).app M).symm
    let v := F.mapIso e ≪≫ (F.commShiftIso (-q)).app _
    have van := ((shiftFunctor _ (-q)).map_isZero (singles q l h)).of_iso v
    exact (DerivedCategory.homologyFunctor (Sh') i).map_isZero (DerivedCategory.Plus.ι.map_isZero van))
  rw [IsZero.iff_id_eq_zero]
  apply DerivedCategory.Plus.ι.map_injective
  exact z.eq_of_src _ _

variable {k : Type} [Field k] [Fintype k] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
  (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
variable {X : Scheme.{0}} (π : W ⟶ Spec (.of k)) (s : X ⟶ Spec (.of (Polynomial k))) (p : X ⟶ W)
  (sq : IsPullback s p (affineLineStructureMap k) π) (j : CompactificationOf (Over.mk (affineLineStructureMap k)))
local notation "L" => (etaleModuleInverseImage.{0,0} Λ s).obj (affineLineArtinSchreierSheaf k Λ ψ B o)
/-- Tensor by the kernel pulled back along the selected coordinate is exact. -/
theorem pivotExact : IsExactTensorRight Λ (L) :=
  isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ s
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o))

/-- Integration of the Fourier coordinate along the Cartesian affine line
over a parameter scheme kills all its bounded constructible complexes. -/
theorem pivotIntegral_bounded (z : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
    (M : DerivedCategory.Plus (Sh)) (a : ℤ) (n : ℕ) (lo : M.IsGE a) (hi : M.IsLE (a+n))
    (co : ∀ q, a ≤ q → q ≤ a+n → IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor (Sh) q).obj M)) :
    IsZero ((derivedLowerShriek.{0,0} p (j.baseChange sq) Λ).obj
      ((etaleModuleDerivedTensorRight Λ (L) (pivotExact ψ B o s)).obj
        ((etaleModuleDerivedInverseImagePlus.{0,0} Λ p).obj M))) := by
  let I := etaleModuleInverseImage.{0,0} Λ p
  let E := MonoidalCategory.tensorRight (L)
  have he := pivotExact ψ B o s
  have := he.1
  have := he.2.1
  have := he.2.2
  let H := derivedLowerShriek.{0,0} p (j.baseChange sq) Λ
  let F := I.mapDerivedCategoryPlus ⋙ E.mapDerivedCategoryPlus ⋙ H
  change IsZero (F.obj M)
  apply zero_onBoundedOfSingles F M a n lo hi
  intro q l h
  let G := (DerivedCategory.Plus.homologyFunctor (Sh) q).obj M
  let eq := E.mapDerivedCategoryPlus.mapIso ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle I 0).app G) ≪≫
    (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle E 0).app (I.obj G)
  exact (isZero_derivedLowerShriek_inverseImage_tensor_affineLineArtinSchreierSheaf k Λ ψ B o z unit
    j π sq G (finite_globalSections_inverseImage_of_isConstructible Λ (co q l h))).of_iso (H.mapIso eq)

section Vector
variable {A : Type} [CommRing A] [Algebra k A] {m : ℕ}
    (v : Fin m → A) (c : A) (i : Fin m)
local notation "P" => (∑ j : Fin m, MvPolynomial.X j * MvPolynomial.C (v j)) + MvPolynomial.C c
local notation "R" => MvPolynomial {j : Fin m // j ≠ i} A
local notation "T" => Spec.map (CommRingCat.ofHom (Polynomial.aeval («R» := k) (P)).toRingHom)
local notation "base" => Spec (.of (R))
local notation "coeffs" => EtaleModules.{0,0} Λ (base)
local notation "phase" => (etaleModuleInverseImage.{0,0} Λ (T)).obj (affineLineArtinSchreierSheaf k Λ ψ B o)
local notation "pr" => affineLineStructureMap k

/-- For an affine-linear vector phase with a unit slope, one coordinate
projection gives compact vanishing for every bounded constructible input
on the remaining coordinates. -/
theorem vectorPhase_boundedPivot (unitSlope : IsUnit (v i))
    (sum : ∑ z : k, ψ z = 0) (order : IsUnit (Fintype.card k : Λ)) (j : CompactificationOf (Over.mk (pr))) :
    ∃ (p : Spec (.of (Poly A m)) ⟶ (base)) (sq : IsPullback (T) p (pr) (Spec.algebraMap k (R))),
      ∀ (M : DerivedCategory.Plus (coeffs)) (a : ℤ) (n : ℕ), M.IsGE a → M.IsLE (a+n) →
        (∀ q, a ≤ q → q ≤ a+n → IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor (coeffs) q).obj M)) →
        IsZero ((derivedLowerShriek.{0,0} p (j.baseChange sq) Λ).obj
          ((etaleModuleDerivedTensorRight Λ (phase) (pivotExact ψ B o (T))).obj
            ((etaleModuleDerivedInverseImagePlus.{0,0} Λ p).obj M))) := by
  obtain ⟨p,sq⟩ := vectorPhase_lineSquare (k := k) v c i unitSlope
  exact ⟨p,sq,pivotIntegral_bounded ψ B o (Spec.algebraMap k (R)) (T) p sq j sum order⟩

end Vector
end DimensionGrowth.Fourier
