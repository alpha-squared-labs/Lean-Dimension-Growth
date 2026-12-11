/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FunctionFields.FourierSeparableCurveBound
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FunctionFields.FourierFunctionFieldAffineCurve
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineBoundaryDimension

/-! Bounded binary coefficients on curves, including non-affine geometric
fibres and compactifications. The change from the étale to the Zariski
topology adds at most the dimension of the underlying spectral space. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections Stacks.EtaleCohomology
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A uniform affine-open bound for one exponent gives a global bound after
adding the dimension of the underlying quasi-compact quasi-separated scheme. -/
theorem FourierAnnihilatorBound.of_affineOpens {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
    (m d s : ℕ) (dim : topologicalKrullDim X ≤ d)
    (affine : ∀ U : X.Opens, IsAffineOpen U → FourierAnnihilatorBound U.toScheme m s) :
    FourierAnnihilatorBound X m (d+s) := by
  intro F ann q high
  apply fourierEtaleCohomology_zero_of_zariskiAffineSections X d s _ F _ q high
  · intro G n hn
    have : SpectralSpace X := {}
    let J := Opens.grothendieckTopology X
    let : HasSheafify J AddCommGrpCat.{1} :=
      GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,0} J
    let : EnoughInjectives (Sheaf J AddCommGrpCat.{1}) :=
      (Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J AddCommGrpCat.{1}).enoughInjectives
    let : HasExt.{1} (Sheaf J AddCommGrpCat.{1}) := hasExt_of_enoughInjectives.{1} _
    exact fourierZariskiCohomology_zero_of_dimension X d G n dim hn
  intro U hU n hn
  let r := etaleRestriction.{0,0} U.ι
  have : r.Additive := ⟨rfl⟩
  have van := affine U hU (r.obj F) (coefficientAnnihilator_map r ann) n hn
  exact (AddCommGrpCat.isZero_iff_subsingleton.mpr van).of_iso (fourierZariskiAffineSectionsIsoH X U F n)

/-- Over a separably closed field of characteristic different from two,
every quasi-compact quasi-separated curve of finite type has binary-power
cohomology zero above degree two for all sheaves of that exponent. -/
theorem fourierSeparableCurve_binaryPowerBound {K : Type} [Field K] [IsSepClosed K] [NeZero (2 : K)]
    {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X] (p : X ⟶ Spec (.of K))
    [LocallyOfFiniteType p] (dim : topologicalKrullDim X ≤ 1) (a : ℕ) :
    FourierAnnihilatorBound X (2^a) 2 := by
  apply FourierAnnihilatorBound.of_affineOpens (2^a) 1 1 dim
  intro U aff
  have : IsAffine U.toScheme := aff
  exact fourierSeparableAffineCurve_binaryPowerBound (U.ι ≫ p)
    (U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans dim) a

/-- Over any algebraic extension of k(t), k algebraically closed of
characteristic different from two, the corresponding bound for a curve is three. -/
theorem fourierFunctionField_curveBound (k E : Type) [Field k] [IsAlgClosed k] [NeZero (2 : k)] [Field E]
    [Algebra (RatFunc k) E] [Algebra.IsAlgebraic (RatFunc k) E]
    {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X] (p : X ⟶ Spec (.of E))
    [LocallyOfFiniteType p] (dim : topologicalKrullDim X ≤ 1) (a : ℕ) :
    FourierAnnihilatorBound X (2^a) 3 := by
  apply FourierAnnihilatorBound.of_affineOpens (2^a) 1 2 dim
  intro U aff
  have : IsAffine U.toScheme := aff
  exact fourierFunctionField_affineCurveBound k E (U.ι ≫ p)
    (U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans dim) a

/-- On a given geometric curve compactification, compactly supported
binary-power coefficients vanish above degree two. -/
theorem fourierSeparableCurve_compactVanishing {K : Type} [Field K] [IsSepClosed K] [NeZero (2 : K)]
    {X U : Scheme.{0}} (p : X ⟶ Spec (.of K)) [IsProper p] (dim : topologicalKrullDim X ≤ 1)
    (j : U ⟶ X) [IsOpenImmersion j] (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{1})
    (a : ℕ) (ann : 2^a • 𝟙 F = 0) (q : ℕ) (high : 2 < q) :
    Subsingleton (Sheaf.H.{1} ((Stacks.EtaleCohomology.extensionByZero.{0,0} j).obj F) q) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian p }
  let J := Stacks.EtaleCohomology.extensionByZero.{0,0} j
  have : J.Additive := inferInstanceAs (Stacks.EtaleCohomology.extensionByZero.{0,0} j).Additive
  exact fourierSeparableCurve_binaryPowerBound p dim a (J.obj F) (coefficientAnnihilator_map J ann) q high

end DimensionGrowth
