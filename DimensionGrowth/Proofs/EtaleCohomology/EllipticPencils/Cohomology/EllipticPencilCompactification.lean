/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactCoefficientTower
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.Algebra.Polynomial.Homogenize
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
public import TauCeti.RingTheory.GradedAlgebra.Basic

/-! A projective-line compactification of the punctured elliptic parameter line.
The identification of the affine chart with the polynomial ring is given
by homogeneous fractions and univariate homogenization. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization Polynomial
namespace DimensionGrowth.EtaleCompactSections
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type) [CommRing k]
local notation "g" => MvPolynomial.homogeneousSubmodule (Fin 2) k
local notation "Y" => (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)
local notation "Z" => Away g Y
namespace ParameterProjectiveLine

abbrev chartPolynomial := (MvPolynomial.aeval (R := k) ![(Polynomial.X : k[X]),1]).toRingHom
local notation "ev" => chartPolynomial k

theorem coordinate_homogeneous : Y ∈ g 1 := (MvPolynomial.mem_homogeneousSubmodule ..).mpr (MvPolynomial.isHomogeneous_X k 1)
theorem chartCoordinate_one : ev Y = 1 := by simp [chartPolynomial]
theorem chartCoordinateUnit : IsUnit (ev Y) := (chartCoordinate_one k) ▸ isUnit_one
abbrev chartEval := Away.lift g ev (chartCoordinateUnit k)

theorem chartEval_fraction (n : ℕ) (a : MvPolynomial (Fin 2) k) (ha : a ∈ g (n • 1)) :
    chartEval k (Away.mk g (coordinate_homogeneous k) n a ha) = ev a := by
  rw [Away.lift_mk]
  simp

theorem chartEval_bijective : Function.Bijective (chartEval k) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective g (coordinate_homogeneous k) z
    rw [chartEval_fraction] at hz
    have hom : a.IsHomogeneous n := by simpa using ha
    have az : a = 0 := (Polynomial.homogenize_eq_of_isHomogeneous hom hz).symm.trans (homogenize_zero _)
    apply val_injective
    rw [Away.val_mk, az, val_zero]
    exact Localization.mk_zero _
  · intro p
    have h : (p.homogenize p.natDegree) ∈ g (p.natDegree • 1) := by
      simp
    exact ⟨_, (chartEval_fraction k p.natDegree _ h).trans (Polynomial.aeval_homogenize_X_one p le_rfl)⟩

abbrev chartEquiv := RingEquiv.ofBijective (chartEval k) (chartEval_bijective k)

theorem base_bijective : Function.Bijective (algebraMap k (g 0)) := by
  constructor
  · intro r s h
    apply MvPolynomial.C_injective (σ := Fin 2)
    exact congrArg Subtype.val h
  intro p
  have hom : (p.val : MvPolynomial (Fin 2) k).IsHomogeneous 0 := p.property
  obtain ⟨c,hc⟩ : ∃ c : k, MvPolynomial.C c = p.val := by
    have h := (MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := p.val)).mpr hom
    exact ⟨_, ((MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp h).symm⟩
  exact ⟨c,Subtype.ext hc⟩

abbrev lineBase := Proj.toSpecZero g ≫ Spec.map (CommRingCat.ofHom (algebraMap k (g 0)))
end ParameterProjectiveLine

open ParameterProjectiveLine

/-- The standard chart [t:1] of the binary projective spectrum. -/
abbrev parameterLineChart := Spec.map (chartEquiv k).toCommRingCatIso.hom ≫ Proj.awayι g Y (coordinate_homogeneous k) one_pos

/-- A proper compactification over the coefficient ring, with the punctured
parameter line embedded in the chart [t:1]. -/
def parameterCompactification (D : k[X]) : TauCeti.Compactification (parameterStructure D) := by
  have : Algebra.FiniteType (g 0) (MvPolynomial (Fin 2) k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (g 0) _
  have : IsIso (CommRingCat.ofHom (algebraMap k (g 0))) := (ConcreteCategory.isIso_iff_bijective _).mpr (base_bijective k)
  have : IsProper (lineBase k) := inferInstanceAs (IsProper (Proj.toSpecZero g ≫ _))
  have : QuasiCompact (parameterInclusion D ≫ parameterLineChart k) := by infer_instance
  refine TauCeti.Compactification.ofHom (parameterInclusion D ≫ parameterLineChart k) (lineBase k) ?_
  rw [Category.assoc]
  apply congrArg (parameterInclusion D ≫ ·)
  rw [Category.assoc,← Category.assoc (Proj.awayι ..), Proj.awayι_toSpecZero, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change chartEval k (algebraMap (g 0) Z (algebraMap k (g 0) x)) = Polynomial.C x
  rw [Away.lift_algebraMap];simp [SetLike.GradeZero.coe_algebraMap]

/-- The geometric points of the chosen affine chart lying outside the
pencil are precisely the prime ideals containing the discriminant. -/
theorem parameterLineChart_mem (D : k[X]) (p : PrimeSpectrum k[X]) :
    parameterLineChart k p ∈ Set.range (parameterCompactification k D).j ↔ D ∉ p.asIdeal := by
  change parameterLineChart k p ∈ Set.range (parameterInclusion D ≫ parameterLineChart k) ↔ _
  have h : parameterLineChart k p ∈ Set.range (parameterInclusion D ≫ parameterLineChart k) ↔
      p ∈ Set.range (parameterInclusion D) := by
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,(parameterLineChart k).isOpenEmbedding.injective hx⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x,rfl⟩
  rw [h]
  change p ∈ Set.range (PrimeSpectrum.comap (algebraMap k[X] (Localization.Away D))) ↔ _
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away D) D]
  exact PrimeSpectrum.mem_basicOpen D p

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections

/-- The geometric character tower has zero integral H_c⁰ on the indicated
projective line. The proper compactification here is constructed over K. -/
theorem projectiveLine_characterCompactLimit (k : Type) [Field k] [Fintype k] {K : Type}
    [Field K] [Algebra k K] [NeZero (2 : K)] [NeZero (3 : K)] (m d e : K) :
    IsZero (limit (characterCompactTower k m d e (parameterCompactification K (fixedSquareDiscriminant m d e)) 0)) :=
  characterCompactLimit_degreeZero k m d e _

end DimensionGrowth.FixedSquareEllipticOpen
