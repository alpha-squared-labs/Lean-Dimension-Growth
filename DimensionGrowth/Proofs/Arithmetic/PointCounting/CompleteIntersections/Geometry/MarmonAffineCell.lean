/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedFreeSpaceShift
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricCompactPointGroups
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityChosenCompactComparison
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonProperBaseChange

/-! Compact cohomology of the geometric affine cells in the hyperplane
filtration of projective space, with all binary coefficient rings. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Marmon
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom EtaleBaseChange
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] (n a : ℕ)
local notation "R" => ZMod (2^(a+1))
local notation "M" => ModuleCat.{0} (R)
local notation "L" X:arg => (constantSheaf (Scheme.smallEtaleTopology X) M).obj (ModuleCat.of (R) (R))
local notation "B" => Spec (.of K)
local notation "U" => Spec (.of (Poly K n))
local notation "proj" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* Poly K n))
local notation "model" => freeSpaceLineModel K K n

private def affineCell_productShift :
    (chartCompactImage (model) (R)).obj (L U) ≅
      (DerivedCategory.Plus.singleFunctor (ModSheaf (B) (R)) (2*n : ℕ)).obj (L B) := by
  have : LocallyOfFiniteType (Spec.algebraMap K K) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  let F := L B
  have line : IsEtaleModuleLine F := Sheaf.isLocallyConstantIn_constantSheaf ⟨Iso.refl _⟩
  exact (chartCompactImage (model) (R)).mapIso
    (arithmeticPullbackConstant M (proj) (ModuleCat.of (R) (R))).symm ≪≫
      freeSpaceLineCompactShift K K (a+1) F line n

/-- The constant sheaf on the affine cell, compactified by a product of
projective lines, has cohomology only in degree twice its dimension. -/
theorem affineCell_productCompact_off (i : ℕ) (off : i ≠ 2*n) :
    IsZero ((fourierCompactModuleFunctor (model).j (R) i).obj (L U)) := by
  let c := affineCell_productShift K n a
  let F := L B
  let H := DerivedCategory.Plus.homologyFunctor (ModSheaf (B) (R)) i
  let E := (DerivedCategory.Plus.singleFunctor (ModSheaf (B) (R)) (2*n : ℕ)).obj F
  have van : IsZero (H.obj E) := by
    by_cases lt : i < 2*n
    · exact DerivedCategory.Plus.isZero_homology_of_isGE E (2*n : ℕ) i (by omega)
    · exact DerivedCategory.Plus.isZero_homology_of_isLE E (2*n : ℕ) i (by omega)
  let e := (Deligne.boundedRightDerivedIso (push (model).p (R)) _ i).symm ≪≫ H.mapIso c
  let Φ := (Scheme.pointSmallEtale (𝟙 (B))).sheafFiber (A := M)
  let := Φ.additive_of_preserves_binary_products
  exact (Φ.map_isZero (van.of_iso e)).of_iso ((compactModulePoint (model) (R) i).app (L U))

private def affineCell_compactModel (C : TauCeti.Compactification (proj)) (i : ℕ) :
    (fourierCompactModuleFunctor C.j (R) i).obj (L U) ≅
      (fourierCompactModuleFunctor (model).j (R) i).obj (L U) := by
  let F := (Functor.const (Discrete Unit)).obj (L U)
  have ann (t : Discrete Unit) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 (F.obj t) = 0 :=
    ⟨2^(a+1),pow_pos (by decide) _,coefficientAnnihilator_of_ring (L U) (ZMod.natCast_self _)⟩
  let e := (compactModels_of_baseChange C (model) F ann (fun h _ ↦ proper_torsionBaseChange h)
    (fun h _ ↦ proper_torsionBaseChange h) i).some
  exact e.app ⟨()⟩

/-- The same vanishing holds on the prescribed compactification, independently
of the chosen boundary, including that of the standard projective chart. -/
theorem affineCell_compact_off (C : TauCeti.Compactification (proj)) (i : ℕ) (off : i ≠ 2*n) :
    IsZero ((fourierCompactModuleFunctor C.j (R) i).obj (L U)) := by
  exact (affineCell_productCompact_off K n a i off).of_iso (affineCell_compactModel K n a C i)

/-- The top compact group of affine n-space is free of rank one over
each finite binary coefficient ring, on every compactification. -/
def affineCell_compactTop (C : TauCeti.Compactification (proj)) :
    (fourierCompactModuleFunctor C.j (R) (2*n)).obj (L U) ≅ ModuleCat.of (R) (R) := by
  let P := Scheme.pointSmallEtale (𝟙 (B))
  let H := DerivedCategory.Plus.homologyFunctor (ModSheaf (B) (R)) (2*n : ℕ)
  let e := (Deligne.boundedRightDerivedIso (push (model).p (R)) _ (2*n)).symm ≪≫
    H.mapIso (affineCell_productShift K n a) ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (2*n : ℕ)).app (L B)
  exact affineCell_compactModel K n a C (2*n) ≪≫ (compactModulePoint (model) (R) (2*n)).app (L U) ≪≫
    P.sheafFiber.mapIso e ≪≫ P.sheafFiberConstantSheafIso (ModuleCat.of (R) (R))

end DimensionGrowth.Marmon
