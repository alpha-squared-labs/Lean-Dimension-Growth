/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleIntegralCurveComponents
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.EtaleCurveCoverCompletion
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.ParameterProjectiveLineCharts

/-! The integral components of the geometric pencil product cover and
their finite normalizations over the binary projective parameter line. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Smoothness of the principal parameter open over its field, including
all nonconstant discriminants. -/
theorem parameterStructure_smoothCurve {k : Type} [Field k] (D : k[X]) :
    SmoothOfRelativeDimension 1 (parameterStructure D) := by
  let g := Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X]))
  have std : Algebra.IsStandardSmoothOfRelativeDimension 1 k (Polynomial k) := by
    let e := MvPolynomial.uniqueAlgEquiv k (Fin 1)
    have : Algebra.IsStandardSmoothOfRelativeDimension 1 k (MvPolynomial (Fin 1) k) := inferInstance
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1 e
  have : SmoothOfRelativeDimension 1 g := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr std)
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (parameterInclusion D ≫ g))

/-- Every finite étale cover of a nonempty principal open of the parameter
line is the finite disjoint union of integral finite étale covers. -/
def parameterCoverComponents {k : Type} [Field k] (D : k[X]) (nz : D ≠ 0)
    {V : Scheme.{0}} (p : V ⟶ parameterOpen D) [IsFinite p] [Etale p] :
    IntegralEtaleComponentFamily p := by
  have : IsDomain (Localization.Away D) := Localization.Away.isDomain nz
  have := parameterStructure_smoothCurve D
  exact finiteEtaleCurveComponents p (parameterStructure D)

namespace ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option maxRecDepth 7000
variable (k : Type) [Field k]
local notation "ProjLine" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)

/-- The two polynomial charts identify every local ring of the projective
parameter line with a localization of the integrally closed ring k[t]. -/
theorem lineStalk_normal (x : ProjLine) : IsIntegrallyClosed ((ProjLine).presheaf.stalk x) := by
  obtain ⟨i,y,rfl⟩ := polynomialCharts_cover k x
  refine ((((polynomialChart k i).isDomain_and_isIntegrallyClosed_stalk_iff_of_isOpenImmersion y).mpr ?_)).2
  refine ⟨inferInstance,?_⟩
  let e := StructureSheaf.stalkIso (Polynomial k) y
  have := isIntegrallyClosed_of_isLocalization (Localization.AtPrime y.asIdeal) y.asIdeal.primeCompl y.asIdeal.primeCompl_le_nonZeroDivisors
  exact IsIntegrallyClosed.of_equiv e.toRingEquiv

/-- The relative normalization in each integral finite étale cover of the
parameter open is finite over the entire projective line. -/
theorem parameterCover_normalization_finite (D : k[X]) {V : Scheme.{0}} [IsIntegral V]
    (h : V ⟶ parameterOpen D) [IsFinite h] [Etale h] :
    IsFinite (h ≫ (parameterCompactification k D).j).fromNormalization := by
  have : IsIntegral (parameterCompactification k D).Xbar := lineIntegral k
  have : LocallyOfFiniteType (lineBase k) := (lineProper k).toLocallyOfFiniteType
  have : IsLocallyNoetherian (parameterCompactification k D).Xbar := LocallyOfFiniteType.isLocallyNoetherian (lineBase k)
  let f := h ≫ (parameterCompactification k D).j
  have : IsDominant f := f.isDominant_of_isOpenMap f.isOpenMap
  exact etaleCover_finiteNormalization (C := (parameterCompactification k D).Xbar) (V := V) f (lineStalk_normal k)

end ParameterProjectiveLine
end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "D" => fixedSquareDiscriminant (inc m) (inc d) (inc e)
local notation "Y" => modTwoProductCover (inc m) (inc d) (inc e) k

/-- The actual geometric product of the nonzero two-torsion and
Artin–Schreier covers decomposes into integral finite étale covers. -/
def modTwoProductCurveComponents : IntegralEtaleComponentFamily (Y).hom :=
  parameterCoverComponents D (discriminant_ne_zero _ _ _) (Y).hom

/-- The structure map of one geometric component to the discriminant open. -/
abbrev modTwoProductComponentMap (i : (modTwoProductCurveComponents m d e).ι) :=
  ((modTwoProductCurveComponents m d e).opens i).ι ≫ (Y).hom

instance (i : (modTwoProductCurveComponents m d e).ι) : IsFinite (modTwoProductComponentMap m d e i) :=
  (modTwoProductCurveComponents m d e).isFinite i

/-- For each actual geometric component, its compactifying normalization
is finite over the projective line. -/
theorem modTwoProductComponent_normalization_finite (i : (modTwoProductCurveComponents m d e).ι) :
    IsFinite (modTwoProductComponentMap m d e i ≫ (parameterCompactification κ D).j).fromNormalization := by
  let F := modTwoProductCurveComponents m d e
  have := F.integral i
  have := F.isFinite i
  have := F.etale i
  exact ParameterProjectiveLine.parameterCover_normalization_finite κ D ((F.opens i).ι ≫ (Y).hom)

/-- The normalization compactification is proper over the geometric field
and contains precisely this component as an open with finite complement. -/
theorem modTwoProductComponent_completion (i : (modTwoProductCurveComponents m d e).ι) :
    let c := parameterCompactification κ D
    let f := modTwoProductComponentMap m d e i ≫ c.j
    IsIntegral f.normalization ∧ IsOpenImmersion f.toNormalization ∧ IsProper (f.fromNormalization ≫ c.p) ∧
      Finite {z : f.normalization // z ∉ Set.range f.toNormalization} := by
  let c := parameterCompactification κ D
  let h := modTwoProductComponentMap m d e i
  have := (modTwoProductCurveComponents m d e).integral i
  have : IsFinite h := (modTwoProductCurveComponents m d e).isFinite i
  have : IsFinite (h ≫ c.j).fromNormalization := modTwoProductComponent_normalization_finite m d e i
  have : Finite {x : c.Xbar // x ∉ Set.range c.j} := Finite.of_equiv _ (discriminantBoundaryEquiv m d e)
  exact ⟨inferInstance,finiteCoverNormalization_open h c.j,inferInstance,finiteCoverNormalization_finiteBoundary h c.j⟩

end DimensionGrowth.FixedSquareEllipticOpen
