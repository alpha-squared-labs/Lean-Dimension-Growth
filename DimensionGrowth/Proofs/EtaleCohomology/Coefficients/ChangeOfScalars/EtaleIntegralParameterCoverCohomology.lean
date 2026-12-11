/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleComponentCompactShapiro
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleComponentCompactDegree
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtalePermutationSchemeDirectImage

/-! Ordinary cohomology of permutation coefficients on the parameter
line and compact cohomology of the entire integral cover. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Polynomial
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] (D : k[X])
local notation "c" => parameterCompactification k D
section Geometry
variable {U : Scheme.{0}} (h : U ⟶ parameterOpen D) [IsFinite h] [Etale h] [IsIntegral U]
local notation "v" => h ≫ (c).j
local notation "N" => (v).normalization
local notation "g" => (v).fromNormalization
local notation "incl" => (v).toNormalization
local instance : IsFinite (g) := ParameterProjectiveLine.parameterCover_normalization_finite k D h
local instance : IsIntegral (c).Xbar := ParameterProjectiveLine.lineIntegral k
local instance : IsDominant (v) := (v).isDominant_of_isOpenMap (v).isOpenMap
attribute [local instance] finiteCoverNormalization_open

/-- The cover-lifting property holds on the entire normalization over the
line, by finite freeness on the two polynomial charts. -/
theorem integralParameterCover_coverLift : HasEtaleCoverLiftNeighborhoods (g) := by
  have : IsDominant ((v).toNormalization ≫ (g)) := by rw [Scheme.Hom.toNormalization_fromNormalization]; infer_instance
  have : IsDominant (g) := IsDominant.of_comp (v).toNormalization (g)
  exact finiteFreeCharts_coverLiftNeighborhoods (g) (fun _ : Bool ↦ .of k[X]) (ParameterProjectiveLine.polynomialChart k)
    (ParameterProjectiveLine.polynomialCharts_cover k) (fun i ↦ finiteCoverPIDChart_sections (g) (ParameterProjectiveLine.polynomialChart k i))

/-- The normalization with its specified finite map is a smooth proper
geometric curve, including in ramified fibres. -/
theorem integralParameterCover_smooth : topologicalKrullDim N = 1 ∧ SmoothOfRelativeDimension 1 ((g) ≫ (c).p) := by
  have : IsAffine U := isAffine_of_isAffineHom h
  have : IsAffineHom (v) := IsAffineHom.of_comp (v) (c).p
  have : LocallyQuasiFinite (v) := inferInstanceAs (LocallyQuasiFinite (h ≫ (c).j))
  have : SmoothOfRelativeDimension 1 (c).p := ParameterProjectiveLine.lineSmooth k
  exact geometricCoverCompletion_smooth (v) (c).p (ParameterProjectiveLine.lineDimension k)

end Geometry

variable (V : (parameterOpen D).Etale) [IsFinite V.hom] [IsIntegral V.left]
local notation "v" => V.hom ≫ (c).j
local notation "N" => (v).normalization
local notation "g" => (v).fromNormalization
local notation "incl" => (v).toNormalization
local instance : Etale V.hom := V.prop
local instance : IsFinite (g) := ParameterProjectiveLine.parameterCover_normalization_finite k D (V := V.left) V.hom
local instance : IsIntegral N := inferInstanceAs (IsIntegral (Scheme.Hom.normalization (X := V.left) (Y := (c).Xbar) (v)))
attribute [local instance] finiteCoverNormalization_open
variable {T : (parameterOpen D).Etale} {I : Type} [Fintype I] (sur : Function.Surjective T.hom)
  (sheet : I → (T ⟶ V)) (enumerates : enumeratesCoverSheets V sheet)
local notation "P" => coverPermutationSheaf (ZMod 2) ((openSite (c).j).obj V)
local notation "H" n:arg => sheafCompose (c).Xbar.smallEtaleTopology (forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} (c).Xbar.smallEtaleTopology n

/-- Compute the ordinary cohomology of the ambient represented module
on the normalized cover in all degrees. -/
def integralParameterCover_ambientCompact (n : ℕ) :
    (H n).obj P ≃+ compactCohomology (incl) (constantModTwoModule V.left) n := by
  let e := (openPermutationExtensionIso (R := ZMod 2) (c).j V).symm ≪≫
    (extensionByZero (c).j (ZMod 2)).mapIso (permutationSchemeDirectImageIso V (ZMod 2) sur sheet enumerates)
  exact ((H n).mapIso e).addCommGroupIsoToAddEquiv.trans
    (normalizationCompactShapiro V.hom (c).j (constantModTwoModule V.left) (integralParameterCover_coverLift D (U := V.left) V.hom) n)

/-- In degree two just the ordinary H² of one puncture can obstruct
identification with the scalar group of order two. -/
def integralParameterCover_ambientDegree [Finite {x : (c).Xbar // x ∉ Set.range (c).j}]
    (o : closedPoints N) (van : Subsingleton (Sheaf.H.{0} (constantModTwoAbelian (curvePuncture o)) 2)) :
    (H 2).obj P ≃+ ZMod 2 := by
  have : Finite {z : N // z ∉ Set.range (incl)} := finiteCoverNormalization_finiteBoundary V.hom (c).j
  obtain ⟨dim,sm⟩ := integralParameterCover_smooth D (U := V.left) V.hom
  let d := smoothCompactCurveDegree ((g) ≫ (c).p) dim (incl)
  exact (integralParameterCover_ambientCompact D V sur sheet enumerates 2).trans
    (AddEquiv.ofBijective d.degree ⟨(d.injective_iff o).mpr van,d.surjective⟩)

end DimensionGrowth.EtaleCompactSections
