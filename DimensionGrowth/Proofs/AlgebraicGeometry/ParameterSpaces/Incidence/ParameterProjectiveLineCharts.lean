/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilGeometricBoundary
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.KrullDimension.PID
public import TauCeti.Topology.KrullDimension.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral

/-! The two polynomial charts of the binary projective spectrum used in the
parameter compactification and its smooth structure over the coefficient field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization Polynomial
namespace DimensionGrowth.EtaleCompactSections.ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k]
local notation "g" => MvPolynomial.homogeneousSubmodule (Fin 2) k
local notation "z" => (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)
local notation "y" => (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)
local notation "A" => Spec (.of (Polynomial k))
local notation "ProjLine" => Proj g

abbrev swapVariables := MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1)
abbrev reversePolynomial := (chartPolynomial k).comp (swapVariables k).toRingEquiv.toRingHom

theorem reverseCoordinateUnit : IsUnit (reversePolynomial k z) := by
  have h : reversePolynomial k z = 1 := by
    simp [reversePolynomial,swapVariables,MvPolynomial.renameEquiv_apply]
  exact h ▸ isUnit_one

abbrev reverseEval := Away.lift g (reversePolynomial k) (reverseCoordinateUnit k)
private theorem zero_homogeneous : z ∈ g 1 := (MvPolynomial.mem_homogeneousSubmodule ..).mpr (MvPolynomial.isHomogeneous_X k 0)

theorem reverseEval_bijective : Function.Bijective (reverseEval k) := by
  have fraction (n : ℕ) (a : MvPolynomial (Fin 2) k) (ha : a ∈ g (n • 1)) :
      reverseEval k (Away.mk g (zero_homogeneous k) n a ha) = reversePolynomial k a := by
    rw [Away.lift_mk]
    have h : reversePolynomial k z = 1 := by
      simp [reversePolynomial,swapVariables,MvPolynomial.renameEquiv_apply]
    simp [h]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective g (zero_homogeneous k) t
    rw [fraction] at ht
    have hom : a.IsHomogeneous n := by simpa using ha
    have hom' : ((swapVariables k) a).IsHomogeneous n := hom.rename_isHomogeneous
    have az : (swapVariables k) a = 0 := (Polynomial.homogenize_eq_of_isHomogeneous hom' ht).symm.trans (homogenize_zero _)
    have zero : a = 0 := (swapVariables k).injective (az.trans (map_zero _).symm)
    apply val_injective
    rw [Away.val_mk,zero,val_zero]
    exact Localization.mk_zero _
  · intro p
    let a := (swapVariables k).symm (p.homogenize p.natDegree)
    have ha : a.IsHomogeneous p.natDegree := (Polynomial.isHomogeneous_homogenize (n := p.natDegree) p).rename_isHomogeneous
    refine ⟨Away.mk g (zero_homogeneous k) p.natDegree a (by simpa using ha),?_⟩
    rw [fraction]
    change chartPolynomial k (swapVariables k a) = p
    rw [show swapVariables k a = p.homogenize p.natDegree from (swapVariables k).apply_symm_apply _]
    exact Polynomial.aeval_homogenize_X_one p le_rfl

abbrev reverseEquiv := RingEquiv.ofBijective (reverseEval k) (reverseEval_bijective k)
abbrev reverseChart := Spec.map (reverseEquiv k).toCommRingCatIso.hom ≫
  Proj.awayι g z ((MvPolynomial.mem_homogeneousSubmodule ..).mpr (MvPolynomial.isHomogeneous_X k 0)) one_pos

theorem chart_over : parameterLineChart k ≫ lineBase k = Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X])) := by
  rw [Category.assoc, ← Category.assoc (Proj.awayι ..),Proj.awayι_toSpecZero,← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change chartEval k (algebraMap (g 0) _ (algebraMap k (g 0) x)) = Polynomial.C x
  rw [Away.lift_algebraMap]; simp [SetLike.GradeZero.coe_algebraMap]

theorem reverseChart_over : reverseChart k ≫ lineBase k = Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X])) := by
  rw [Category.assoc, ← Category.assoc (Proj.awayι ..),Proj.awayι_toSpecZero,← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change reverseEval k (algebraMap (g 0) _ (algebraMap k (g 0) x)) = Polynomial.C x
  rw [Away.lift_algebraMap]; simp [SetLike.GradeZero.coe_algebraMap,reversePolynomial,swapVariables,chartPolynomial,MvPolynomial.renameEquiv_apply]

/-- The finite and infinite affine charts on the binary projective line. -/
def polynomialChart (i : Bool) : A ⟶ ProjLine := if i then reverseChart k else parameterLineChart k

instance (i : Bool) : IsOpenImmersion (polynomialChart k i) := by
  cases i with
  | false => exact inferInstanceAs (IsOpenImmersion (parameterLineChart k))
  | true => exact inferInstanceAs (IsOpenImmersion (reverseChart k))

theorem polynomialCharts_cover (p : ProjLine) : ∃ i, p ∈ Set.range (polynomialChart k i) := by
  classical
  by_cases h : p ∈ Set.range (parameterLineChart k)
  · exact ⟨false,h⟩
  · refine ⟨true,?_⟩
    change p ∈ (reverseChart k).opensRange
    rw [Scheme.Hom.opensRange_comp_of_isIso,Proj.opensRange_awayι,Proj.mem_basicOpen]
    apply x_coordinate_notMem k p
    exact Classical.not_not.mp (mt (parameterChart_mem_iff k p).mpr h)

theorem lineIntegral : IsIntegral ProjLine := by
  apply Proj.isIntegral_of_isDomain
  intro h
  have mem := HomogeneousIdeal.mem_irrelevant_of_mem g one_pos (coordinate_homogeneous k)
  rw [h] at mem
  exact MvPolynomial.X_ne_zero (1 : Fin 2) (show y = 0 from mem)

theorem lineProper : IsProper (lineBase k) := by
  have : Algebra.FiniteType (g 0) (MvPolynomial (Fin 2) k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (g 0) _
  have : IsIso (CommRingCat.ofHom (algebraMap k (g 0))) := (ConcreteCategory.isIso_iff_bijective _).mpr (base_bijective k)
  exact inferInstanceAs (IsProper (Proj.toSpecZero g ≫ _))

theorem lineDimension : topologicalKrullDim ProjLine = 1 := by
  have dimA : topologicalKrullDim A = 1 := (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (Polynomial k)).trans
    (IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField k))
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding (Y := fun _ : Bool ↦ ↥A)
    (fun i ↦ polynomialChart k i) (fun i ↦ (polynomialChart k i).isOpenEmbedding) (polynomialCharts_cover k)]
  simp [dimA]

theorem lineSmooth : SmoothOfRelativeDimension 1 (lineBase k) := by
  have std : Algebra.IsStandardSmoothOfRelativeDimension 1 k (Polynomial k) := by
    let e := MvPolynomial.uniqueAlgEquiv k (Fin 1)
    have : Algebra.IsStandardSmoothOfRelativeDimension 1 k (MvPolynomial (Fin 1) k) := inferInstance
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1 e
  have poly : SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X]))) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr std)
  let cover : (ProjLine).OpenCover := Scheme.Cover.mkOfCovers Bool (fun _ ↦ A) (polynomialChart k) (polynomialCharts_cover k)
  have (i : cover.I₀) : IsAffine (cover.X i) := inferInstanceAs (IsAffine A)
  apply HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension 1) cover
  intro i
  apply (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension 1)).mp
  change SmoothOfRelativeDimension 1 (polynomialChart k i ≫ lineBase k)
  cases i with
  | false => exact (chart_over k) ▸ poly
  | true => exact (reverseChart_over k) ▸ poly

/-- The point at infinity, with closedness supplied by its open complement. -/
def infinityClosedPoint : closedPoints ProjLine :=
  ⟨parameterInfinity k,by
    change IsClosed {parameterInfinity k}
    have eq : {parameterInfinity k} = (Set.range (parameterLineChart k))ᶜ := by
      ext x
      exact (notMem_parameterLineChart_iff k x).symm
    rw [eq]
    exact (parameterLineChart k).isOpenEmbedding.isOpen_range.isClosed_compl⟩

end DimensionGrowth.EtaleCompactSections.ParameterProjectiveLine
