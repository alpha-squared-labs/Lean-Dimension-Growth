/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtComparison
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveModelCohomology
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-! An integral chart has the same compact Ext groups on an arbitrary
compactification as on the scheme-theoretic closure of the chart. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace DimensionGrowth
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A finite change of the ambient scheme which is an isomorphism over the
open interior compares the genuine module Ext groups of both models. -/
def fourierStacksExtFiniteModel {U X Y : Scheme.{0}} (i : U ⟶ X) (j : U ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j] (g : X ⟶ Y) [IsFinite g]
    (square : IsPullback (𝟙 U) i j g) (R : Type) [CommRing R] (d : ℕ) :
    fourierStacksConstantCompactExt j R d ≃+ fourierStacksConstantCompactExt i R d := by
  let F := (constantSheaf U.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)
  let outer := (fourierStacksConstantCompactEquiv j R d).trans (fourierStacksConstantCompactExtEquiv j R d)
  let inner := (fourierStacksConstantCompactEquiv i R d).trans (fourierStacksConstantCompactExtEquiv i R d)
  exact outer.symm.trans ((sharedOpen_compactCohomology i j g square F d).trans inner)

/-- The schematic closure, with its finite closed immersion into the old
ambient scheme, computes the same compact groups in every degree. -/
def fourierStacksExtSchematicClosure {Z Y : Scheme.{0}} (j : Z ⟶ Y)
    [IsOpenImmersion j] [QuasiCompact j] (R : Type) [CommRing R] (d : ℕ) :
    fourierStacksConstantCompactExt j R d ≃+ fourierStacksConstantCompactExt j.toImage R d := by
  apply fourierStacksExtFiniteModel j.toImage j j.imageι
  exact IsPullback.of_horiz_isIso_mono ⟨(Category.id_comp j).trans j.toImage_imageι.symm⟩

/-- To compute top degree for smooth irreducible charts it suffices to use
compactifications with integral ambient scheme and dense interior, in every
dimension. The coefficient ring and the degree are unchanged. -/
theorem fourierStacksExtTopDegree_iff_integralModel (K : Type) [Field K] (e : ℕ) :
    FourierStacksExtTopDegree K e ↔
      ∀ (Z : Scheme.{0}) (p : Z ⟶ Spec (.of K)) [SmoothOfRelativeDimension e p]
        [NoetherianSpace Z] [IrreducibleSpace Z] (M : CompactificationOf (Over.mk p)),
        IsIntegral M.space → DenseRange M.immersion → ∀ n : ℕ,
          Nonempty (fourierStacksConstantCompactExt M.immersion (ZMod (2^n)) (2*e) ≃+ ZMod (2^n)) := by
  constructor
  · intro degree Z p _ _ _ M _ _ n
    exact degree Z p M n
  · intro degree Z p _ _ _ M n
    have : Smooth p := SmoothOfRelativeDimension.smooth e p
    have : IsReduced Z := p.isReduced_of_smooth
    have : IsIntegral Z := isIntegral_of_irreducibleSpace_of_isReduced Z
    let j : Z ⟶ M.space := M.immersion
    have : IsOpenImmersion j := M.property.1
    have : QuasiCompact j := quasiCompact_of_noetherianSpace_source j
    let q := j.imageι ≫ M.toBase
    let f : Over.mk p ⟶ Over.mk q := Over.homMk j.toImage (by
      change j.toImage ≫ j.imageι ≫ M.toBase = p
      rw [← Category.assoc,Scheme.Hom.toImage_imageι]
      exact M.obj.hom.w)
    let N : CompactificationOf (Over.mk p) :=
      ⟨StructuredArrow.mk f, inferInstanceAs (IsOpenImmersion j.toImage), inferInstanceAs (IsProper q)⟩
    exact (degree Z p N (inferInstanceAs (IsIntegral j.image)) j.toImage.denseRange n).map
      fun inner ↦ (fourierStacksExtSchematicClosure j _ _).trans inner

end DimensionGrowth
