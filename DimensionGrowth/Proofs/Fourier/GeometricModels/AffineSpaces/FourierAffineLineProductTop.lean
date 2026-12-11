/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierProperCurveInduction
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineGeometricBase
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineGeometricFibre
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular

/-! Binary top cohomology for the actual compactified affine-line product
over a normal integral proper geometric base. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable (K : Type) [Field K]
local notation "π" => standardCompactLineProjection K
local notation "T" => standardLineProjectiveCompactification K
variable {C : Scheme.{0}} (c : C ⟶ Spec (.of K))
local notation "X" => (T).baseChange c
local notation "w" => pullback.fst (T).p c

private theorem affineLine_geometricallyIrreducible : GeometricallyIrreducible (π) := by
  constructor
  intro E _ y Z a b sq
  let : Algebra K E := (Spec.preimage y).hom.toAlgebra
  have eq : Spec.map (CommRingCat.ofHom (algebraMap K E)) = y := Spec.map_preimage _
  rw [← eq] at sq
  let t := TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial K E
  let e := sq.isoPullback ≪≫ t.isoPullback.symm
  exact (Scheme.homeoOfIso e).irreducibleSpace_iff.mpr (inferInstanceAs (IrreducibleSpace (Spec (.of (Polynomial E)) : Scheme.{0})))

private theorem compactLine_fibreDimension {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ C) :
    topologicalKrullDim (pullback (X).p s : Scheme.{0}) = 1 := by
  let : Algebra K Ω := (Spec.preimage (s ≫ c)).hom.toAlgebra
  have eq : Spec.map (CommRingCat.ofHom (algebraMap K Ω)) = s ≫ c := Spec.map_preimage _
  have square := (IsPullback.of_hasPullback (X).p s).paste_horiz (IsPullback.of_hasPullback (T).p c)
  rw [← eq] at square
  let e := square.isoPullback ≪≫ (projectiveFieldMap_cartesian (K := K) (Ω := Ω)).isoPullback.symm
  exact (Scheme.homeoOfIso e).isHomeomorph.topologicalKrullDim_eq.trans (lineDimension Ω)

private abbrev productPolynomialChartOpen (b : Bool) : (T).Xbar.Opens := (polynomialChart K b).opensRange

variable [IsAlgClosed K] [NeZero (2 : K)]

/-- The compact binary top group of the affine-line product is the ordinary
binary top group of its proper base, with a degree shift of two. -/
theorem fourierAffineLineProductCompactTop [IsIntegral C] [IsNormal C] [IsProper c]
    (e : ℕ) (dim : topologicalKrullDim C ≤ (e+1 : ℕ)) :
    Nonempty (fourierStacksConstantCompactExt (X).j (ZMod 2) (2*(e+2)) ≃+ fourierOrdinaryConstantBinary C (2*(e+1))) := by
  have sf : SmoothOfRelativeDimension 1 (T).p := lineSmooth K
  have : SmoothOfRelativeDimension 1 (π) := (T).obj.ι_π ▸
    (inferInstanceAs (SmoothOfRelativeDimension (0+1) ((T).j ≫ (T).p)))
  have : GeometricallyIrreducible (π) := affineLine_geometricallyIrreducible K
  let O (b : Bool) := (w) ⁻¹ᵁ productPolynomialChartOpen K b
  have aff (b : Bool) : IsAffineHom ((O b).ι ≫ (X).p) := by
    have : IsAffine (productPolynomialChartOpen K b).toScheme := isAffineOpen_opensRange (polynomialChart K b)
    have : IsAffineHom ((productPolynomialChartOpen K b).ι ≫ (T).p) := inferInstance
    exact MorphismProperty.of_isPullback
      ((isPullback_morphismRestrict (w) (productPolynomialChartOpen K b)).paste_vert (IsPullback.of_hasPullback (T).p c)) this
  have : IsAffineHom ((O false).ι ≫ (X).p) := aff false
  have : IsAffineHom ((O true).ι ≫ (X).p) := aff true
  have cover : O false ⊔ O true = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨b,hb⟩ := polynomialCharts_cover K ((w) z)
    cases b with
    | false => exact Or.inl hb
    | true => exact Or.inr hb
  exact fourierSmoothFamilyCompactTop c e dim (pullback.snd (π) c) (X) (O false) (O true) cover
    (fun s ↦ (compactLine_fibreDimension K c s).le)

/-- In particular the original binary compact group of the affine-line
product over a proper smooth irreducible curve has exactly two elements. -/
theorem fourierAffineLineProductCurveTop [IsProper c] [SmoothOfRelativeDimension 1 c] [IrreducibleSpace C] :
    Nonempty (fourierStacksConstantCompactExt (X).j (ZMod 2) 4 ≃+ ZMod 2) := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 _
  have : IsReduced C := c.isReduced_of_smooth
  have : IsIntegral C := isIntegral_of_irreducibleSpace_of_isReduced C
  have : IsNormal C := isNormal_of_isRegular C (isRegular_of_smooth_over_field c)
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  have dim := fourierSmoothIntegral_dimension c 1
  obtain ⟨edge⟩ := fourierAffineLineProductCompactTop K c 0 (by simpa using dim.le)
  obtain ⟨degree⟩ := fourierIrreducibleProperCurveTop c (by simpa using dim)
  exact ⟨edge.trans degree⟩

end DimensionGrowth
