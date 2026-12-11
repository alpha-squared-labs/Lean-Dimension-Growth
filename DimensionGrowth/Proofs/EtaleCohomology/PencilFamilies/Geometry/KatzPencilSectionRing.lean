/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzHilbertProjectiveFlat
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzProjectiveCohomology
public import StacksFrontier.AlgebraicGeometry.AmpleFiniteAvoidance.Basic
public import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic
import StacksFrontier.AlgebraicGeometry.SectionRingProjIso.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import StacksFrontier.RingTheory.HomogeneousLocalization.AwayFlatOverBase
import StacksFrontier.AlgebraicGeometry.SectionRatioNoAmple.Pullback
import StacksFrontier.AlgebraicGeometry.SectionRingGeometric.UnitScalar
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Ample HomogeneousLocalization
open Stacks.AmpleFiniteAvoidance (grading)
open Stacks.GradedSections (sectionRing powSections)
open Stacks.TensorPowers (natTensorPow)
open Stacks.SectionRingGeometric (unitScalarAddEquiv schemeGlobalSectionsAddEquiv globalSection_unitComp)
open Stacks.SectionRingProjMorphism.ToSpecZero
open Stacks.SectionRingProjMorphism (projHomOfIsAmple)
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Coefficients in the degree-zero part of the section ring of a polarized scheme over R. -/
def sectionRingCoefficient {R : Type} [CommRing R] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of R)) (M : Y.Modules) [IsInvertibleModule Y M] : R →+* grading M 0 :=
  let e := RingEquiv.ofBijective (degZeroRingHom M) (bijective_degZeroRingHom M)
  e.symm.toRingHom.comp ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom

/-- The canonical isomorphism of a proper polarized scheme with the Proj of its section ring
is over the prescribed affine base. -/
private theorem sectionRingProj_over_base {R : Type} [CommRing R] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of R)) (M : Y.Modules) [IsInvertibleModule Y M] (amp : IsAmple Y M) :
    projHomOfIsAmple M amp ≫ Proj.toSpecZero (grading M) ≫ Spec.map (CommRingCat.ofHom (sectionRingCoefficient f M)) = f := by
  rw [← Category.assoc, projHomOfIsAmple_toSpecZero M amp, Category.assoc, ← Spec.map_comp]
  have h : CommRingCat.ofHom (sectionRingCoefficient f M) ≫ CommRingCat.ofHom (degZeroRingHom M) =
      (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop := by
    apply CommRingCat.hom_ext
    ext r
    exact (RingEquiv.ofBijective (degZeroRingHom M) (bijective_degZeroRingHom M)).apply_symm_apply _
  rw [h, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- For a proper polarized scheme over an affine base, testing its flatness is equivalent
to testing the indicated morphism of its actual graded section ring. -/
theorem flat_iff_sectionRingProj_flat {R : Type} [CommRing R] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of R)) [IsProper f] (M : Y.Modules) [IsInvertibleModule Y M] (amp : IsAmple Y M) :
    Flat f ↔ Flat (Proj.toSpecZero (grading M) ≫ Spec.map (CommRingCat.ofHom (sectionRingCoefficient f M))) := by
  have := Stacks.SectionRingProjIso.isIso_projHomOfIsAmple_of_isProper M amp f
  conv_lhs => rw [← sectionRingProj_over_base f M amp]
  exact MorphismProperty.cancel_left_of_respectsIso (P := @Flat) _ _

/-- An affine morphism pulls the ambient polarization back to an ample invertible module. -/
theorem sectionPolarization_ample {X Y : Scheme.{0}} (i : Y ⟶ X) [IsAffineHom i]
    (M : X.Modules) [IsInvertibleModule X M] (amp : IsAmple X M) :
    IsAmple Y ((Scheme.Modules.pullback i).obj M) :=
  Stacks.SectionRatioNoAmple.isAmple_modulePullback_of_isQuasiAffineHom i M amp

section
variable {R : Type} [CommRing R] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of R))
  (M : Y.Modules) [IsInvertibleModule Y M]

/-- The action of the affine base on the graded ring of all powers of the polarization. -/
@[expose, reducible] def sectionBaseAlgebra : Algebra R (sectionRing M) :=
  ((SetLike.GradeZero.subring (grading M)).subtype.comp (sectionRingCoefficient f M)).toAlgebra

/-- Reading a grading as submodules over the base does not change the flatness
test on the original projective spectrum. -/
private theorem proj_flat_of_toSubmodules_flat {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
    {σ : Type*} [SetLike σ S] [AddSubgroupClass σ S] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (h₀ : ∀ b : B, algebraMap B S b ∈ 𝒜 0)
    (flat : Flat (Proj.toSpecZero (GradedRing.toSubmodules 𝒜 h₀) ≫
      Spec.map (CommRingCat.ofHom (algebraMap B (GradedRing.toSubmodules 𝒜 h₀ 0))))) :
    Flat (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (GradedRing.toGradeZero 𝒜 h₀))) := by
  let ℬ := GradedRing.toSubmodules 𝒜 h₀
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @AlgebraicGeometry.Flat.{0})
    (Proj.affineOpenCover 𝒜).openCover).mpr ?_
  intro i
  let x := i.2.val
  have hx : x ∈ ℬ i.1.val := i.2.property
  have hf : Flat (Proj.awayι ℬ x hx i.1.property ≫ Proj.toSpecZero ℬ ≫
      Spec.map (CommRingCat.ofHom (algebraMap B (ℬ 0)))) := by infer_instance
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp] at hf
  change Flat (Proj.awayι 𝒜 x i.2.property i.1.property ≫ _ ≫ _)
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  apply Flat.SpecMap_iff.mpr
  change ((fromZeroRingHom 𝒜 (.powers x)).comp (GradedRing.toGradeZero 𝒜 h₀)).Flat
  let e := Away.toSubmodulesEquiv 𝒜 h₀ x
  rw [← RingHom.Flat.comp_iff_of_bijective_left (g := e.toRingHom) e.bijective,
    show e.toRingHom.comp ((fromZeroRingHom 𝒜 (.powers x)).comp (GradedRing.toGradeZero 𝒜 h₀)) =
      algebraMap B (Away ℬ x) from RingHom.ext (Away.toSubmodulesEquiv_fromZeroRingHom_comp 𝒜 h₀ x)]
  exact Flat.SpecMap_iff.mp hf

/-- The actual degree-j submodule of the section ring over the chosen base. -/
@[reducible] def sectionRingPieces : letI := sectionBaseAlgebra f M
    ℕ → Submodule R (sectionRing M) :=
  letI := sectionBaseAlgebra f M
  GradedRing.toSubmodules (grading M) (fun r : R ↦ (sectionRingCoefficient f M r).property)

private theorem sectionRingCoefficient_apply (r : R) :
    (sectionRingCoefficient f M r : sectionRing M) = DirectSum.of (powSections M) 0
      ((unitScalarAddEquiv Y).symm (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom r)) := by
  let c := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom r
  let b := (unitScalarAddEquiv Y).symm c
  have h : degZeroRingHom M ⟨DirectSum.of (powSections M) 0 b, ⟨b, rfl⟩⟩ = c := by
    change Stacks.SectionRingChartMap.ratioR M (unitSec M) _ (DirectSum.of (powSections M) 0 b) = c
    rw [Stacks.SectionRingChartMap.ratioR_of]
    apply Stacks.SectionRingChartMap.ratio_unique
    rw [resTop_top, resTop_top]
    have hb := globalSection_unitComp Y b (unitSec M)
    rw [show Stacks.SectionRingGeometric.unitScalar Y b = c from (unitScalarAddEquiv Y).apply_symm_apply c] at hb
    exact (congrArg (schemeGlobalSectionsAddEquiv Y _) (Category.comp_id b).symm).trans hb
  exact congrArg Subtype.val ((bijective_degZeroRingHom M).1
    (((RingEquiv.ofBijective (degZeroRingHom M) (bijective_degZeroRingHom M)).apply_symm_apply c).trans h.symm))

/-- The j-th piece of the section ring is the module of global sections of the
j-th tensor power, linearly over the original affine base. -/
def sectionRingPieceEquiv (j : ℕ) : letI := sectionBaseAlgebra f M
    letI := Module.compHom Γ(natTensorPow M j, ⊤) ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
    sectionRingPieces f M j ≃ₗ[R] Γ(natTensorPow M j, ⊤) := by
  letI := sectionBaseAlgebra f M
  letI := Module.compHom Γ(natTensorPow M j, ⊤) ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  let e := (Stacks.ExternalGrading.summandEquiv (powSections M) j).symm.trans
    (schemeGlobalSectionsAddEquiv Y (natTensorPow M j))
  refine { e with map_smul' := ?_ }
  intro r z
  obtain ⟨s, hs⟩ := z.property
  let c := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom r
  let b := (unitScalarAddEquiv Y).symm c
  have h : (r • z : sectionRingPieces f M j).val = DirectSum.of (powSections M) j (b ≫ s) := by
    change r • (z.val : sectionRing M) = _
    rw [Algebra.smul_def, show algebraMap R (sectionRing M) r = (sectionRingCoefficient f M r : sectionRing M) from rfl,
      sectionRingCoefficient_apply, ← hs, mul_comm]
    exact DirectSum.of_mul_of _ _
  change schemeGlobalSectionsAddEquiv Y _ ((↑(r • z : sectionRingPieces f M j) : sectionRing M) j) =
    c • schemeGlobalSectionsAddEquiv Y _ ((z.val : sectionRing M) j)
  rw [h, ← hs, DirectSum.of_eq_same, DirectSum.of_eq_same, globalSection_unitComp]
  rw [show Stacks.SectionRingGeometric.unitScalar Y b = c from (unitScalarAddEquiv Y).apply_symm_apply c]

/-- Each piece of the section ring of a projective scheme over a Noetherian ring is finite. -/
theorem sectionRingPiece_finite [IsNoetherianRing R] (hf : IsProjectiveMorphism f) (j : ℕ) :
    letI := sectionBaseAlgebra f M
    Module.Finite R (sectionRingPieces f M j) := by
  let _ := sectionBaseAlgebra f M
  let _ := Module.compHom Γ(natTensorPow M j, ⊤) ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  have := isProper_of_isProjectiveMorphism f hf
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _
    (Stacks.SectionProduct.isInvertibleModule_natTensorPow M j)
  have hcoh := Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible Y (natTensorPow M j)
  have := projective_sections_finite f hf _ hcoh
  exact Module.Finite.equiv (sectionRingPieceEquiv f M j).symm

/-- For a proper polarized scheme over a PID, eventual agreement of the dimensions
of its section-ring pieces at each closed point with their generic dimensions implies flatness. -/
theorem flat_of_sectionRing_fibreRank [IsDomain R] [IsPrincipalIdealRing R] [IsProper f]
    (amp : IsAmple Y M) : letI := sectionBaseAlgebra f M
    (∀ j, Module.Finite R (sectionRingPieces f M j)) →
    (∀ (p : Ideal R) [p.IsPrime], p ≠ ⊥ → ∃ N : ℕ, ∀ j ≥ N,
      Module.finrank p.ResidueField (p.Fiber (sectionRingPieces f M j)) =
      Module.finrank (⊥ : Ideal R).ResidueField ((⊥ : Ideal R).Fiber (sectionRingPieces f M j))) →
    Flat f := by
  let _ := sectionBaseAlgebra f M
  intro finite same
  apply (flat_iff_sectionRingProj_flat f M amp).mpr
  exact proj_flat_of_toSubmodules_flat (grading M) (fun r : R ↦ (sectionRingCoefficient f M r).property)
    (proj_flat_of_pointwise_eventual_fibreRank (sectionRingPieces f M) finite same)

/-- Dimension after tensoring the global sections of a power of the polarization
with the residue field of a prime of the base. -/
def sectionFibreRank (j : ℕ) (p : Ideal R) [p.IsPrime] : ℕ :=
  letI := Module.compHom Γ(natTensorPow M j, ⊤) ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  Module.finrank p.ResidueField (p.Fiber Γ(natTensorPow M j, ⊤))

/-- The projective flatness criterion over a PID stated entirely in terms of the
ordinary global sections of the given line bundle and the original base morphism. -/
theorem projective_flat_of_sectionFibreRank [IsDomain R] [IsPrincipalIdealRing R]
    (hf : IsProjectiveMorphism f) (amp : IsAmple Y M)
    (same : ∀ (p : Ideal R) [p.IsPrime], p ≠ ⊥ → ∃ N : ℕ, ∀ j ≥ N,
      sectionFibreRank f M j p = sectionFibreRank f M j ⊥) : Flat f := by
  let _ := sectionBaseAlgebra f M
  have := isProper_of_isProjectiveMorphism f hf
  apply flat_of_sectionRing_fibreRank f M amp (sectionRingPiece_finite f M hf)
  intro p hp hn
  obtain ⟨N, hN⟩ := same p hn
  refine ⟨N, fun j hj ↦ ?_⟩
  have rank (q : Ideal R) [q.IsPrime] :
      Module.finrank q.ResidueField (q.Fiber (sectionRingPieces f M j)) = sectionFibreRank f M j q := by
    let _ := Module.compHom Γ(natTensorPow M j, ⊤) ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
    exact (LinearEquiv.baseChange R q.ResidueField _ _ (sectionRingPieceEquiv f M j)).finrank_eq
  rw [rank, rank, hN j hj]

/-- Read the fibre rank in the integer-power notation used for Hilbert polynomials. -/
theorem sectionFibreRank_eq_power (j : ℕ) (p : Ideal R) [p.IsPrime] :
    let D := tensorPowModule Y M (j : ℤ)
    letI := Module.compHom Γ(D, ⊤) ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
    sectionFibreRank f M j p = Module.finrank p.ResidueField (p.Fiber Γ(D, ⊤)) := by
  let rank (B : Y.Modules) :=
    letI := Module.compHom Γ(B, ⊤) ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
    Module.finrank p.ResidueField (p.Fiber Γ(B, ⊤))
  exact congrArg rank (Stacks.SectionRingGeometric.natTensorPow_eq_tensorPow
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf Y) M j)

end

end DimensionGrowth.Katz
