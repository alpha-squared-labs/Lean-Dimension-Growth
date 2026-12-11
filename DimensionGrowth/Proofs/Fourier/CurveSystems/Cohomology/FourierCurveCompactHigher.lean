/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtCurveTop
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleFunctionFieldHigherUnits
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistHigherGenericUnits

/-! Binary cohomology above degree two on a smooth geometric curve, in
any open compactification. The boundary in the proper model may contain
entire additional components. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace DimensionGrowth
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] finiteCoverNormalization_open

private theorem compactHigher_of_parameterChart {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)]
    {W Z X : Scheme.{0}} [IsIntegral W] [CompactSpace W] (u : W ⟶ Z) [IsOpenImmersion u]
    [Finite {x : Z // x ∉ Set.range u}] (j : Z ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (.of K)) [IsProper f] (D : Polynomial K) (nz : D≠0)
    (π : W ⟶ parameterOpen D) [IsFinite π] [Etale π]
    (over : π ≫ parameterStructure D=(u ≫ j) ≫ f) (a d : ℕ) :
    let R := ZMod (2^a)
    Subsingleton (compactCohomology j
      ((constantSheaf Z.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)) (d+3)) := by
  intro R
  let L (B : Scheme.{0}) := (constantSheaf B.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)
  let H := extensionByZero (u ≫ j) R ⋙ sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat R) AddCommGrpCat) ⋙
    Sheaf.functorH.{0} X.smallEtaleTopology (d+3)
  let exc := (compactCohomology_cofiniteInterior u j f (L Z) (d+1)).trans
    (H.mapIso (arithmeticPullbackConstant (ModuleCat.{0} R) u (ModuleCat.of R R))).addCommGroupIsoToAddEquiv
  let v := π ≫ (parameterCompactification K D).j
  let q := v.fromNormalization ≫ (parameterCompactification K D).p
  have : IsFinite v.fromNormalization := ParameterProjectiveLine.parameterCover_normalization_finite K D π
  have : Finite {x : v.normalization // x ∉ Set.range v.toNormalization} := integralParameterCurve_finiteBoundary D nz π
  obtain ⟨dim,sm⟩ := integralParameterCover_smooth D π
  let model := parameterCurve_compactModelEquiv (u ≫ j) D π f over (L W) (d+3)
  have : CompactSpace v.normalization := QuasiCompact.compactSpace_of_compactSpace q
  have := geometricCurve_binary_H_ge_three q dim (twoUnit_of_base q) d a
  have : Subsingleton (compactCohomology v.toNormalization (L W) (d+3)) :=
    (compactConstantCohomology_finiteBoundary v.toNormalization q (ModuleCat.of R R) (d+1)).injective.subsingleton
  exact (exc.trans model).injective.subsingleton

theorem fourierCurve_compactConstantHigher {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)]
    {Z X : Scheme.{0}} (p : Z ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 p]
    [NoetherianSpace Z] [IrreducibleSpace Z] (j : Z ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (.of K)) [IsProper f] (fac : j ≫ f = p) (a d : ℕ) :
    let R := ZMod (2^a)
    Subsingleton (compactCohomology j
      ((constantSheaf Z.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)) (d+3)) := by
  intro R
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have : IsReduced Z := p.isReduced_of_smooth
  have : IsIntegral Z := isIntegral_of_irreducibleSpace_of_isReduced Z
  obtain ⟨W,integral,compact,u,openU,cofinite,D,nz,π,fin,et,base⟩ := fourierSmoothCurve_parameterChart p
  exact compactHigher_of_parameterChart u j f D nz π (by rw [base,Category.assoc,fac]) a d

/-- A singular affine integral curve also has no compactly supported constant
binary cohomology above degree two, on every proper model. -/
theorem fourierIntegralAffineCurve_compactHigher {K A : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    (dim : ringKrullDim A=1) {X : Scheme.{0}} (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (.of K)) [IsProper f] (over : j ≫ f=Spec.algebraMap K A) (a d : ℕ) :
    let R := ZMod (2^a)
    Subsingleton (compactCohomology j
      ((constantSheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)) (d+3)) := by
  obtain ⟨t,nt,D,nz,π,fin,et,line,small⟩ := CurveInterpolation.exists_finite_etale_specAway K A dim
  have : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors nt)
  let u := Spec.algebraMap A (Localization.Away t)
  have ran : Set.range u=(PrimeSpectrum.basicOpen t : Set (PrimeSpectrum A)) := PrimeSpectrum.localization_away_comap_range _ _
  have finite : Finite {x : Spec (.of A) // x ∉ Set.range u} := by
    change Finite (↥((Set.range u)ᶜ : Set (Spec (.of A))))
    apply Set.Finite.to_subtype
    rw [ran,PrimeSpectrum.basicOpen_eq_zeroLocus_compl,compl_compl]
    exact small
  have p : parameterStructure D=Spec.algebraMap K (Localization.Away D) := by
    rw [parameterStructure,parameterInclusion,←Spec.map_comp]
    apply congrArg Spec.map
    ext z
    exact (IsScalarTower.algebraMap_apply K (Polynomial K) (Localization.Away D) z).symm
  apply compactHigher_of_parameterChart u j f D nz π _ a d
  rw [p,line,Category.assoc,over]
  change Spec.algebraMap K (Localization.Away t)=Spec.map _ ≫ Spec.map _
  rw [←Spec.map_comp]
  apply congrArg Spec.map
  ext z
  exact IsScalarTower.algebraMap_apply K A (Localization.Away t) z

theorem fourierStacksExtCurve_higher {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)]
    {Z : Scheme.{0}} (p : Z ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 p]
    [NoetherianSpace Z] [IrreducibleSpace Z] (M : CompactificationOf (Over.mk p)) (a d : ℕ) :
    Subsingleton (fourierStacksConstantCompactExt M.immersion (ZMod (2^a)) (d+3)) := by
  have : IsOpenImmersion M.immersion := M.property.1
  have : IsProper M.toBase := M.property.2
  have van := fourierCurve_compactConstantHigher p M.immersion M.toBase M.obj.hom.w a d
  let e := ((fourierStacksConstantCompactExtEquiv M.immersion _ (d+3)).symm.trans
    (fourierStacksConstantCompactEquiv M.immersion (ZMod (2^a)) (d+3)).symm)
  exact ⟨fun x y ↦ e.injective (van.elim _ _)⟩

end DimensionGrowth
