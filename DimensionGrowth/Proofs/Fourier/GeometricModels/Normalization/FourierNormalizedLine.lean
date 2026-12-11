/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModules
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierAntidiagonalCoordinates

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionKernel
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositeDegreeVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionExact
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionTwist

/-! The normalized integral transform on the finite-coefficient étale derived
category of the actual affine line. Its square on a constructible sheaf is in
ordinary degree zero and detects the zero sheaf. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated AlgebraicGeometry
  MonoidalCategory Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  fourierTransformCommShift isTriangulated_fourierTransform
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 140000
set_option autoImplicit false
variable (k Λ : Type) [Field k] [Fintype k] [CommRing Λ] [Finite Λ]
    (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "p" => affineLineStructureMap k
variable (j : CompactificationOf (Over.mk (affineLineStructureMap k)))
local notation "A₀" => EtaleModules.{0,0} Λ (Spec (.of (Polynomial k)))
local notation "D₀" => DerivedCategory.Plus (A₀)

/-- The Fourier–Deligne functor with the dimension-one cohomological shift. -/
@[expose] def normalizedLineTransform : (D₀) ⥤ (D₀) := (fourierTransform k Λ ψ B o j) ⋙ shiftFunctor (D₀) (1 : ℤ)

/-- The double normalization shifts the square of the unnormalized integral transform by two. -/
def normalizedLineSquareIso (X : D₀) : (normalizedLineTransform k Λ ψ B o j).obj ((normalizedLineTransform k Λ ψ B o j).obj X) ≅ ((fourierTransform k Λ ψ B o j).obj ((fourierTransform k Λ ψ B o j).obj X))⟦(2 : ℤ)⟧ :=
  (shiftFunctor (D₀) (1 : ℤ)).mapIso (((fourierTransform k Λ ψ B o j).commShiftIso (1 : ℤ)).app ((fourierTransform k Λ ψ B o j).obj X)) ≪≫
    ((shiftFunctorAdd' (D₀) (1 : ℤ) 1 2 (by norm_num)).app _).symm

/-- Compute an ordinary cohomology sheaf of the normalized square at the
correct signed degree of the original integral functor. -/
def normalizedLineSquareCohomologyIso (X : D₀) (i : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (A₀) i).obj ((normalizedLineTransform k Λ ψ B o j).obj ((normalizedLineTransform k Λ ψ B o j).obj X)) ≅
      (DerivedCategory.Plus.homologyFunctor (A₀) (2+i)).obj ((fourierTransform k Λ ψ B o j).obj ((fourierTransform k Λ ψ B o j).obj X)) :=
  (DerivedCategory.Plus.homologyFunctor (A₀) i).mapIso (normalizedLineSquareIso k Λ ψ B o j X) ≪≫
    ((DerivedCategory.Plus.homologyFunctor (A₀) 0).shiftIso 2 i (2+i) rfl).app _

variable (jQ : CompactificationOf (Over.mk (tripleProduct₂₃ (affineLineStructureMap k) (affineLineStructureMap k) (affineLineStructureMap k) ≫ pullback.snd (affineLineStructureMap k) (affineLineStructureMap k))))
    (zeroSum : ∑ a : k, ψ a = 0) (unit : IsUnit (Fintype.card k : Λ))
    (F : EtaleModules.{0,0} Λ (Spec (.of (Polynomial k))))
local notation "singleF" => (DerivedCategory.Plus.singleFunctor (A₀) 0).obj F

include zeroSum unit jQ in
/-- On a constructible finite-coefficient input sheaf the normalized square
is concentrated in ordinary degree zero. -/
theorem normalizedLineSquare_offDegree (hF : IsConstructibleEtaleModule Λ F) (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor (A₀) i).obj ((normalizedLineTransform k Λ ψ B o j).obj ((normalizedLineTransform k Λ ψ B o j).obj (singleF)))) := by
  apply (isZero_homology_fourierTransform_comp k Λ ψ B o zeroSum unit j jQ F
    (finite_globalSections_inverseImage_of_isConstructible Λ hF) (2+i) (by omega)).of_iso
  exact normalizedLineSquareCohomologyIso k Λ ψ B o j (singleF) i

include zeroSum unit jQ in
/-- The ordinary degree-zero sheaf of this square detects vanishing. -/
theorem normalizedLineSquare_detectsZero (hF : IsConstructibleEtaleModule Λ F)
    (zero : IsZero ((DerivedCategory.Plus.homologyFunctor (A₀) 0).obj ((normalizedLineTransform k Λ ψ B o j).obj ((normalizedLineTransform k Λ ψ B o j).obj (singleF))))) :
    IsZero F := by
  apply isZero_of_isZero_homology_two_fourierTransform_comp k Λ ψ B o zeroSum unit j jQ F
    (finite_globalSections_inverseImage_of_isConstructible Λ hF)
  exact zero.of_iso (normalizedLineSquareCohomologyIso k Λ ψ B o j (singleF) 0).symm

include zeroSum unit jQ in
/-- On a finite locally free sheaf, the surviving cohomology sheaf is its
pullback by negation tensored with the actual top compact cohomology of the line. -/
theorem normalizedLineSquare_lisse (hF : IsLocallyFreeEtaleModule Λ F) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor (A₀) 0).obj ((normalizedLineTransform k Λ ψ B o j).obj ((normalizedLineTransform k Λ ψ B o j).obj (singleF))) ≅
      (etaleModuleInverseImage.{0,0} Λ (p)).obj ((DerivedCategory.Plus.homologyFunctor _ 2).obj
        ((derivedLowerShriek.{0,0} (p) j Λ).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj (𝟙_ (A₀))))) ⊗
        (etaleModuleInverseImage.{0,0} Λ (affineLineNeg k)).obj F) := by
  obtain ⟨t⟩ := nonempty_homology_fourierTransform_comp_iso_tensor Λ k ψ B o zeroSum unit j jQ F hF 2
  exact ⟨normalizedLineSquareCohomologyIso k Λ ψ B o j (singleF) 0 ≪≫ t⟩

include zeroSum unit jQ in
/-- On a bounded complex with constructible cohomology the square of the
normalized transform has no ordinary cohomology in degrees where the input
vanishes. This holds also for gaps inside its cohomological amplitude. -/
theorem normalizedLineSquare_vanishes (X : D₀) (a : ℤ) (n : ℕ)
    (lo : X.IsGE a) (hi : X.IsLE (a+n))
    (finite : ∀ q, a ≤ q → q ≤ a+n → IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor (A₀) q).obj X))
    (i : ℤ) (van : IsZero ((DerivedCategory.Plus.homologyFunctor (A₀) i).obj X)) :
    IsZero ((DerivedCategory.Plus.homologyFunctor (A₀) i).obj ((normalizedLineTransform k Λ ψ B o j).obj ((normalizedLineTransform k Λ ψ B o j).obj X))) := by
  let G := ((fourierTransform k Λ ψ B o j) ⋙ (fourierTransform k Λ ψ B o j)) ⋙ DerivedCategory.Plus.ι
  suffices h : IsZero ((DerivedCategory.homologyFunctor (A₀) (2+i)).obj (G.obj X)) from
    h.of_iso (normalizedLineSquareCohomologyIso k Λ ψ B o j X i)
  apply Stacks.CompositeDegreeVanishing.isZero_homology_map_obj_of_bounded G (2+i) a n X lo hi
  intro q l u
  let M := (DerivedCategory.Plus.homologyFunctor (A₀) q).obj X
  let M₀ := (DerivedCategory.Plus.singleFunctor (A₀) 0).obj M
  by_cases eq : q = i
  · subst q
    exact Functor.map_isZero _ (G.map_isZero ((DerivedCategory.Plus.singleFunctor (A₀) i).map_isZero van))
  have eM : (DerivedCategory.Plus.singleFunctor (A₀) q).obj M ≅ M₀⟦-q⟧ :=
    (((DerivedCategory.Plus.singleFunctors (A₀)).shiftIso (-q) q 0 (by omega)).app M).symm
  have z := isZero_homology_fourierTransform_comp k Λ ψ B o zeroSum unit j jQ M
    (finite_globalSections_inverseImage_of_isConstructible Λ (finite q l u)) (2+i-q) (by omega)
  exact z.of_iso ((DerivedCategory.homologyFunctor (A₀) (2+i)).mapIso
    (G.mapIso eM ≪≫ (G.commShiftIso (-q)).app M₀) ≪≫
    ((DerivedCategory.homologyFunctor (A₀) 0).shiftIso (-q) (2+i) (2+i-q) (by omega)).app (G.obj M₀))

end DimensionGrowth.Fourier
