/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusKappaCoinvariants
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.EtaleFundamental.GaloisCategoryAxioms
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleEquivalence
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleGaloisCategory
public import Mathlib.CategoryTheory.Whiskering
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierRepresentedCurveTop

/-! Comparison of the geometric fundamental group of an affine scheme with
the natural automorphisms of its algebra-valued fibre functor. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry CommAlgCat
namespace DimensionGrowth

variable (A Ω : Type) [CommRing A] [Field Ω] [IsAlgClosed Ω] [Algebra A Ω]

def ratioAffineSchemePoint : GeometricPoint (Spec (.of A)) where
  residueField := Ω
  hom := Spec.algebraMap A Ω

set_option quotPrecheck false
local notation "x" => ratioAffineSchemePoint A Ω
local notation "F" => finiteEtaleFiberFunctor (x)
local notation "T" => FiniteEtale.fiber.{0} A Ω

/-- A geometric lift on an affine finite étale cover is a point of its algebra. -/
def ratioAffineSchemeFiberIso :
    (T) ⋙ FintypeCat.incl ≅ finiteEtaleSpecPoint A ⋙ (F) :=
  NatIso.ofComponents
    (fun Y ↦ (Spec.homEquivAlgHom (R := A) (A := Y.unop.obj) (B := Ω)).symm.toIso)
    (fun {Y Z} f ↦ by
      ext v
      change Y.unop.obj →ₐ[A] Ω at v
      apply Subtype.ext
      change Spec.map (CommRingCat.ofHom ((v.comp f.unop.hom.hom) : Z.unop.obj →+* Ω)) =
        Spec.map (CommRingCat.ofHom (v : Y.unop.obj →+* Ω)) ≫ Spec.map (CommRingCat.ofHom f.unop.hom.hom.toRingHom)
      rw [←Spec.map_comp]
      rfl)

variable [ConnectedSpace (Spec (.of A))]
local notation "L" => finiteEtaleFiberFintypeFunctor (Spec (.of A)) (x)

private def ratioAffineFiniteIso : finiteEtaleSpecPoint A ⋙ (L) ≅ (T) :=
  Functor.fullyFaithfulCancelRight FintypeCat.incl (ratioAffineSchemeFiberIso A Ω).symm

/-- On an affine scheme the two geometric fibre automorphism groups agree. -/
def ratioAffineSchemeGroup :
    EtaleFundamentalGroup (Spec (.of A)) (x) ≃* Aut (T) := by
  letI := finiteEtaleSpecPoint_isEquivalence A
  let e := (finiteEtaleSpecPoint A).asEquivalence.symm.congrLeft (E := FintypeCat)
  exact (((autContinuousMulEquivEtaleFundamentalGroup _ (x)).symm.toMulEquiv).trans
    (e.fullyFaithfulFunctor.autMulEquivOfFullyFaithful (L))).trans (ratioAffineFiniteIso A Ω).conjAut

/-- Evaluation on finite covers gives the same topology under the comparison. -/
theorem ratioAffineSchemeGroup_continuous : Continuous (ratioAffineSchemeGroup A Ω) := by
  exact (ratioAffineFiniteIso A Ω).continuous_conjAut.comp
    ((PreGaloisCategory.continuous_mapAut_whiskeringLeft (finiteEtaleSpecPoint A) (L)).comp
      (autContinuousMulEquivEtaleFundamentalGroup _ (x)).symm.continuous)

end DimensionGrowth
