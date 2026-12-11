/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPolynomialFiniteTop
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseCompactFibre
import StacksFrontier.AlgebraicGeometry.Curves.AffineLineShiftFiniteEtale
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseCompactSupportZero
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierGenericCoinvariantFibreSplit
import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegree

/-! In Deligne (8.10) integrating one separated phase concentrates its
compact direct image in degree one at every prime-power precision. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Polynomial
open Stacks.ArtinSchreier Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.PhasePair
open ArtinSchreierTwist.SchemeMonodromy
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [Fintype k] (ℓ n : ℕ) [Fact ℓ.Prime]
    (ψ : AddChar k (ZMod (ℓ^(n+1)))) (B : BigEtaleSite.{0})
local notation "R" => ZMod (ℓ^(n+1))
local notation "K" => AlgebraicClosure k
local notation "f" => affineLineStructureMap k
variable (j : CompactificationOf (Over.mk (affineLineStructureMap k))) (P : k[X])
    (pos : 0 < P.natDegree) (tame : ¬ringChar k ∣ P.natDegree) (nt : ψ ≠ 1) (aux : ℓ ≠ ringChar k)

include pos tame nt aux in
/-- Every finite-level compact cohomology group of the polynomial line
outside degree one is zero, independently of its base point. -/
theorem polynomialPhase_finiteConcentrated (y : GeometricPoint (Spec (.of k[X]))) (i : ℤ) (off : i ≠ 1) :
    Subsingleton ((compactSupportSheafCohomology (R) (f) j (K) i).obj
      (phaseLevelSheaf (R) ψ B (schemeSizeBelow_spec_polynomial k B) y P)) := by
  let G := phaseLevelSheaf (R) ψ B (schemeSizeBelow_spec_polynomial k B) y P
  have : LocallyOfFiniteType (f) := locallyOfFiniteType_specPolynomial k
  have : IsCurve k (f) := Stacks.GenericFiniteEtale.isCurve_specMap_polynomial k
  have : Smooth (f) := (Stacks.GenericFiniteEtale.smoothOfRelativeDimension_specMap_polynomial k).smooth
  by_cases neg : i < 0
  · let g := specAlgebraMap k (K)
    have hz := isZero_compactlySupportedCohomologyGroup_single_of_neg (K) (pullback.snd (f) g)
      (compactificationFieldBaseChange (f) j (K)) (R) ((etaleModuleInverseImage.{0,0} (R) (pullback.fst (f) g)).obj G) i neg
    exact ModuleCat.subsingleton_of_isZero (hz.of_iso
      (compactSupportSheafCohomologyIsoCompactlySupportedCohomologyGroup (R) (f) j (K) G i))
  by_cases large : 2 < i
  · exact ModuleCat.subsingleton_of_isZero (isZero_compactSupportFrobeniusCohomologyGroup_single_of_topologicalKrullDim_le
      (f) j (K) (ℓ^(n+1)) G 1 (IsCurve.topologicalKrullDim_eq_one (k := k) («f» := (f))).le i (by omega))
  rcases (show i = 0 ∨ i = 2 by omega) with rfl | rfl
  · apply ModuleCat.subsingleton_of_isZero
    apply isZero_compactSupportFrobeniusCohomologyGroup_zero_of_isFiniteTypeLocallyConstant (f) j (K) (R) G
    exact isLocallyConstantWith_of_imp (R) (fun E h ↦ (ModuleCat.isFG_iff E).2 h.2)
      (isLocallyFreeEtaleModule_artinSchreierLevelSheaf k _ P (R) ψ B _ y (fibreLift (k := k) P y))
  · let z := polynomialGenericPoint k (K) (AlgebraicClosure (RatFunc (K)))
    let e := (nonempty_artinSchreierLevelSheaf_basePoint_iso k k[X] P (R) ψ B (schemeSizeBelow_spec_polynomial k B) y z
      (fibreLift (k := k) P y) (fibreLift (k := k) P z)).some
    have := polynomialPhase_finiteTop ℓ n ψ B P j pos tame nt aux
    exact ((compactSupportSheafCohomology (R) (f) j (K) 2).mapIso e).toLinearEquiv.injective.subsingleton

include pos tame nt aux in
theorem polynomialPhase_arithmeticConcentrated (i : ℤ) (off : i ≠ 1) :
    IsZero (arithmeticLineCohomology k (R) ψ B j P i) := by
  have : LocallyOfFiniteType (f) := locallyOfFiniteType_specPolynomial k
  exact arithmeticCompactZero_of_geometric (R) (f) j (K) _ i
    (polynomialPhase_finiteConcentrated k ℓ n ψ B j P pos tame nt aux _ i off)

variable (m : ℕ) (x : GeometricPoint (Spec (.of (MvPolynomial (Fin (m+1)) k))))
  (Q : MvPolynomial (Fin m) k)
local notation "g" => Spec.algebraMap k (MvPolynomial (Fin m) k)
local notation "y" => x.map (coordinateSpec k (tailCoordinates k m))
local notation "tail" => phaseLevelSheaf (R) ψ B (schemeSizeBelow_spec_mvPolynomial k B (Fin m)) (y) Q

include pos tame nt aux in
/-- This is a vanishing sheaf on the entire arithmetic base. The
remaining phase is an arbitrary polynomial in all the other variables. -/
theorem separatedCoordinateCompactConcentrated (i : ℤ) (off : i ≠ 1) :
    IsZero (separatedCoordinateCohomology k (R) ψ B m x j P Q i) := by
  have line := polynomialPhase_arithmeticConcentrated k ℓ n ψ B j P pos tame nt aux i off
  have hQ := isLocallyFreeEtaleModule_artinSchreierLevelSheaf k _ Q (R) ψ B (schemeSizeBelow_spec_mvPolynomial k B (Fin m)) (y) (fibreLift (k := k) Q (y))
  have := (additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_of_isLocallyConstantWith (tail) hQ).1
  exact ((tensorRight (tail)).map_isZero ((etaleModuleInverseImage.{0,0} (R) (g)).map_isZero line)).of_iso
    (separatedCoordinateCompactIso k m (R) ψ B x (y) j P Q i)

include pos tame nt aux in
/-- The derived projection is the degree-one single complex of the
arithmetic line group pulled to the base and twisted by the tail phase. -/
def separatedCoordinateDerivedSingle :
    (derivedLowerShriek.{0,0} (coordinateSpec k (tailCoordinates k m)) (j.baseChange (affineCoordinateSquare k m)) (R)).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (phaseLevelSheaf (R) ψ B
        (schemeSizeBelow_spec_mvPolynomial k B (Fin (m+1))) x (firstCoordinate k m P + tailCoordinates k m Q))) ≅
      (DerivedCategory.Plus.singleFunctor _ 1).obj
        ((etaleModuleInverseImage.{0,0} (R) (g)).obj (arithmeticLineCohomology k (R) ψ B j P 1) ⊗ (tail)) := by
  let e := (DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero _ 1
    (separatedCoordinateCompactConcentrated k ℓ n ψ B j P pos tame nt aux m x Q)).some
  exact DerivedCategory.TStructure.t.plus.fullyFaithfulι.preimageIso (e ≪≫
    (DerivedCategory.singleFunctor _ 1).mapIso (separatedCoordinateCompactIso k m (R) ψ B x (y) j P Q 1) ≪≫
    ((DerivedCategory.Plus.singleFunctorιIso _ 1).app _).symm)

end DimensionGrowth.PhasePair
