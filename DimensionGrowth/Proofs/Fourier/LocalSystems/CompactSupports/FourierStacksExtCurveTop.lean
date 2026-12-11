/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtCurveChart
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveInteriorExcision
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveModelCohomology
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-! The genuine Stacks constant-coefficient Ext group in top degree on an
arbitrary smooth irreducible curve, computed on every given compactification. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace DimensionGrowth
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] finiteCoverNormalization_open

/-- Over an algebraically closed field of characteristic different from two,
every smooth irreducible curve has cyclic compact Ext in degree two at every
binary precision. The proper model may be singular or contain extra components. -/
theorem fourierStacksExtTopDegree_one (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] :
    FourierStacksExtTopDegree K 1 := by
  intro Z p _ _ _ M n
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have : IsReduced Z := p.isReduced_of_smooth
  have : IsIntegral Z := isIntegral_of_irreducibleSpace_of_isReduced Z
  obtain ⟨W,integral,compact,u,openU,cofinite,D,nz,π,fin,et,base⟩ := fourierSmoothCurve_parameterChart p
  let j := M.immersion
  let f := M.toBase
  have : IsOpenImmersion j := M.property.1
  have : IsProper f := M.property.2
  have fac : j ≫ f = p := M.obj.hom.w
  have over : π ≫ parameterStructure D = (u ≫ j) ≫ f := by rw [base,Category.assoc,fac]
  let R := ZMod (2^n)
  let L (B : Scheme.{0}) := (constantSheaf B.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)
  let H := extensionByZero (u ≫ j) R ⋙ sheafCompose M.space.smallEtaleTopology (forget₂ (ModuleCat R) AddCommGrpCat) ⋙
    Sheaf.functorH.{0} M.space.smallEtaleTopology 2
  let exc := (compactCohomology_cofiniteInterior u j f (L Z) 0).trans
    (H.mapIso (arithmeticPullbackConstant (ModuleCat.{0} R) u (ModuleCat.of R R))).addCommGroupIsoToAddEquiv
  let v := π ≫ (parameterCompactification K D).j
  let q := v.fromNormalization ≫ (parameterCompactification K D).p
  have : IsFinite v.fromNormalization := ParameterProjectiveLine.parameterCover_normalization_finite K D π
  have : Finite {x : v.normalization // x ∉ Set.range v.toNormalization} := integralParameterCurve_finiteBoundary D nz π
  obtain ⟨dim,sm⟩ := integralParameterCover_smooth D π
  let model := parameterCurve_compactModelEquiv (u ≫ j) D π f over (L W) 2
  let degree := geometricCurve_compactTwoPowerDegree q dim v.toNormalization n
  exact ⟨(fourierStacksConstantCompactExtEquiv j R 2).symm.trans
    ((fourierStacksConstantCompactEquiv j R 2).symm.trans (exc.trans (model.trans degree)))⟩

/-- The geometric input in the Fourier fibre theorem, specialized to the
algebraic closure of the finite field of odd characteristic. -/
theorem fourierStacksExtTopDegree_algCurve (k : Type) [Field k] [Fintype k] (odd : ringChar k ≠ 2) :
    FourierStacksExtTopDegree (Alg k) 1 := by
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  exact fourierStacksExtTopDegree_one (Alg k)

/-- The family of positive-dimensional geometric inputs now only requires
the calculations starting in dimension two. -/
theorem fourierStacksExtTopDegree_positive_iff_from_two (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] :
    (∀ e : ℕ, FourierStacksExtTopDegree K (e+1)) ↔ (∀ e : ℕ, FourierStacksExtTopDegree K (e+2)) :=
  ⟨fun h e ↦ h (e+1),fun h e ↦ by cases e with
    | zero => exact fourierStacksExtTopDegree_one K
    | succ e => exact h e⟩

end DimensionGrowth
