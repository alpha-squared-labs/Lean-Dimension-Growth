/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
/-
The presentation calculation follows the Tau Ceti contributors,
RingTheory.Smooth.Jacobian and RingTheory.Etale.JacobianOpen, revision
76161b5b, licensed under Apache 2.0.
-/
module

public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-! A square polynomial system over an affine base has nonsingular
solutions over every geometric point of a Zariski open. The open contains
every base point with a given nonsingular solution. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.CurveInterpolation

variable {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ]
  (p : σ → MvPolynomial σ R)

/-- Determinant with variables indexing rows and equations indexing
columns. Transposition preserves the usual Jacobian determinant. -/
def contactJacobian : MvPolynomial σ R := (Matrix.of fun i j ↦ pderiv i (p j)).det

private abbrev Q := MvPolynomial σ R ⧸ Ideal.span (Set.range p)
private def presentation : Algebra.PreSubmersivePresentation R (Q p) σ σ :=
  .naive id Function.injective_id
private abbrev J := Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range p)) (contactJacobian p))

private lemma presentation_jacobian :
    (presentation p).jacobian = Ideal.Quotient.mk _ (contactJacobian p) := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  congr 2 with i j
  simp [presentation]

private instance : Algebra.IsStandardSmoothOfRelativeDimension 0 R (J p) := by
  let P := presentation p
  have : IsLocalization.Away P.jacobian (J p) := by rw [show P.jacobian = _ from presentation_jacobian p]; infer_instance
  let L := Algebra.PreSubmersivePresentation.localizationAway (J p) P.jacobian
  let LP : Algebra.SubmersivePresentation R (J p) (Unit ⊕ σ) (Unit ⊕ σ) :=
    { L.comp P with
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def,
          Algebra.PreSubmersivePresentation.localizationAway_jacobian]
        exact (IsLocalization.Away.algebraMap_isUnit P.jacobian).mul (IsLocalization.Away.algebraMap_isUnit P.jacobian) }
  apply LP.isStandardSmoothOfRelativeDimension
  exact (L.dimension_comp_eq_dimension_add_dimension P).trans (by simp [Algebra.Presentation.dimension])

private def baseMorphism : Spec (.of (J p)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (J p)))

private instance : Etale (baseMorphism p) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

private def coordinates : MvPolynomial σ R →+* J p :=
  (algebraMap (Q p) (J p)).comp (Ideal.Quotient.mk _)

private lemma coordinates_C (r : R) : coordinates p (C r) = algebraMap R (J p) r := rfl

/-- The locus of geometric parameters having a nonsingular solution of a
square system is open. This characterizes its points by explicit polynomial
equations and a determinant, and works for positive characteristic. -/
theorem exists_open_nonsingular_fibres : ∃ V : (Spec (.of R)).Opens, ∀ {k : Type} [Field k] [IsAlgClosed k]
    (φ : R →+* k), (Spec.map (CommRingCat.ofHom φ)) (IsLocalRing.closedPoint k) ∈ V ↔
      ∃ x : σ → k, (∀ i, eval₂Hom φ x (p i) = 0) ∧ eval₂Hom φ x (contactJacobian p) ≠ 0 := by
  let π := baseMorphism p
  refine ⟨⟨Set.range π,π.isOpenMap.isOpen_range⟩, ?_⟩
  intro k _ _ φ
  change (Spec.map (CommRingCat.ofHom φ)) (IsLocalRing.closedPoint k) ∈ Set.range π ↔ _
  rw [← π.exists_comp_eq_iff_mem_range]
  constructor
  · rintro ⟨z,hz⟩
    let θ := (Spec.preimage z).hom
    have comp : θ.comp (algebraMap R (J p)) = φ := by
      have h := congrArg Spec.preimage hz
      simp only [Spec.preimage_comp,π,baseMorphism,Spec.preimage_map] at h
      exact congrArg CommRingCat.Hom.hom h
    let x (i : σ) := θ (coordinates p (X i))
    have ev : eval₂Hom φ x = θ.comp (coordinates p) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simpa only [eval₂Hom_C,RingHom.comp_apply,coordinates_C] using (RingHom.congr_fun comp r).symm
      · intro i; exact eval₂Hom_X' φ x i
    refine ⟨x, fun i ↦ ?_, ?_⟩
    · rw [ev]
      change θ (algebraMap (Q p) (J p) (Ideal.Quotient.mk (Ideal.span (Set.range p)) (p i))) = 0
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))]
    · rw [ev]
      exact ((IsLocalization.Away.algebraMap_isUnit (S := J p) (Ideal.Quotient.mk (Ideal.span (Set.range p)) (contactJacobian p))).map θ).ne_zero
  · rintro ⟨x,zeros,unit⟩
    let ε := eval₂Hom φ x
    let liftQ : Q p →+* k := Ideal.Quotient.lift _ ε
      (fun _ ha ↦ RingHom.mem_ker.mp (Ideal.span_le.mpr (Set.range_subset_iff.mpr
        fun i ↦ RingHom.mem_ker.mpr (zeros i)) ha))
    let θ : J p →+* k := IsLocalization.Away.lift (Ideal.Quotient.mk _ (contactJacobian p))
      (g := liftQ) (isUnit_iff_ne_zero.mpr unit)
    refine ⟨Spec.map (CommRingCat.ofHom θ), ?_⟩
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    congr 1
    ext r
    change θ (algebraMap (Q p) (J p) (Ideal.Quotient.mk _ (C r))) = φ r
    rw [IsLocalization.Away.lift_eq]
    exact eval₂Hom_C φ x r

end DimensionGrowth.CurveInterpolation
