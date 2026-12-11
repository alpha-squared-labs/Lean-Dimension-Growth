/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperAffineOpen
public import StacksFrontier.AlgebraicGeometry.ProjClosedImmersion.Quotient

/-! On the boundary D = 0 of H = T D the fixed equations, H and D cut
out a constant projective family over the whole parameter line. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.Katz.ProjectivePencil
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {n r : ℕ} (P : ProjectivePencil k n r)
def baseForms : Fin (r+1+1) → Poly k (n+1) := Fin.snoc (Fin.snoc P.equations P.H) P.D
def baseDegrees : Fin (r+1+1) → ℕ := Fin.snoc (Fin.snoc (fun j ↦ (P.homogeneous j).choose) P.degree) P.degree

theorem baseForms_homogeneous (j : Fin (r+1+1)) : (P.baseForms j).IsHomogeneous (P.baseDegrees j) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simpa [baseForms,baseDegrees] using P.homD
  · refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simpa [baseForms,baseDegrees] using P.homH
    · simpa [baseForms,baseDegrees] using (P.homogeneous i).choose_spec

local notation "A₀" => Polynomial k
local notation "ι" => MvPolynomial.map (Polynomial.C : k →+* A₀) (σ := Fin (n+1))
local notation "fs" => (fun j ↦ (ι) (P.baseForms j))
local notation "J" => Marmon.equationsIdeal A₀ (fs) P.baseDegrees (fun j ↦ (P.baseForms_homogeneous j).map _)
local notation "B" => quotientPieces (J)
local notation "π" => Ideal.Quotient.mk P.ideal.toIdeal
local notation "D" => (ι) P.D

/-- The equality of defining ideals, including multiplicities. -/
theorem boundaryIdeal_le_iff (I : Ideal (Poly A₀ (n+1))) :
    (J).toIdeal ≤ I ↔ P.ideal.toIdeal ≤ I ∧ D ∈ I := by
  change Ideal.span (Set.range ((ι) ∘ (Fin.snoc (Fin.snoc P.equations P.H) P.D))) ≤ I ↔
    Ideal.span (insert P.memberEquation (Set.range fun i ↦ (ι) (P.equations i))) ≤ I ∧ D ∈ I
  rw [Fin.comp_snoc,Fin.comp_snoc]
  simp only [Fin.range_snoc,Ideal.span_le,Set.insert_subset_iff,Function.comp_def,memberEquation]
  constructor
  · rintro ⟨hd,hh,rest⟩
    exact ⟨⟨I.sub_mem hh (I.mul_mem_left _ hd),rest⟩,hd⟩
  · rintro ⟨⟨h,rest⟩,hd⟩
    exact ⟨hd,(sub_add_cancel ((ι) P.H) _ ▸ I.add_mem h (I.mul_mem_left _ hd)),rest⟩

theorem boundaryContains : P.ideal.toIdeal ≤ (J).toIdeal :=
  ((P.boundaryIdeal_le_iff _).mp le_rfl).1

def boundaryQuotient : P.grading →+*ᵍ (B) where
  __ := Ideal.Quotient.factor (boundaryContains P)
  map_mem {_ _} := by
    rintro ⟨z,hz,rfl⟩
    exact ⟨z,hz,rfl⟩

local notation "φ" => P.boundaryQuotient
theorem boundaryQuotient_surjective : Function.Surjective (φ) :=
  Ideal.Quotient.factor_surjective (boundaryContains P)

def boundaryInclusion : AlgebraicGeometry.Proj (B) ⟶ P.totalSpace :=
  Proj.map (φ) (Proj.irrelevant_le_map_of_surjective (φ) (boundaryQuotient_surjective P))

instance : IsClosedImmersion P.boundaryInclusion :=
  Proj.isClosedImmersion_map_of_surjective _ (boundaryQuotient_surjective P)

theorem boundaryInclusion_over : P.boundaryInclusion ≫ P.projection =
    Marmon.projectiveProjection A₀ (fs) P.baseDegrees (fun j ↦ (P.baseForms_homogeneous j).map _) := by
  unfold boundaryInclusion projection Marmon.projectiveProjection
  rw [Proj.map_toSpecZero_assoc,← Spec.map_comp]
  apply congrArg (Proj.toSpecZero (B) ≫ ·)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun _ ↦ rfl

/-- The restriction of the pencil to its closed boundary is the base
change of the fixed projective base locus over the ground field. -/
theorem boundary_isPullback : IsPullback
    (Marmon.fibreBaseProjection (S := A₀) P.baseForms P.baseDegrees P.baseForms_homogeneous)
    (P.boundaryInclusion ≫ P.projection)
    (Marmon.projectiveProjection k P.baseForms P.baseDegrees P.baseForms_homogeneous)
    (Spec.algebraMap k A₀) := by
  rw [P.boundaryInclusion_over]
  exact Marmon.fibreBaseProjection_isPullback ..

theorem mem_boundaryInclusion_range (x : P.totalSpace) :
    x ∈ Set.range P.boundaryInclusion ↔ (π) (D) ∈ x.asHomogeneousIdeal := by
  constructor
  · rintro ⟨y,rfl⟩
    change Ideal.Quotient.mk (J).toIdeal (D) ∈ y.asHomogeneousIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (((P.boundaryIdeal_le_iff _).mp le_rfl).2)]
    exact y.asHomogeneousIdeal.toIdeal.zero_mem
  · intro hd
    let I := x.asHomogeneousIdeal.toIdeal
    have incl : P.ideal.toIdeal ≤ I.comap (π) := by
      intro z hz
      change (π) z ∈ I
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz]
      exact I.zero_mem
    have contain := (P.boundaryIdeal_le_iff (I.comap (π))).mpr ⟨incl,hd⟩
    have ker : RingHom.ker (φ).toRingHom ≤ I := by
      rintro z hz
      obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
      exact contain (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    let J' := x.asHomogeneousIdeal.map (φ)
    have recover : (J'.comap (φ)).toIdeal = I := by
      change Ideal.comap (φ).toRingHom (Ideal.map (φ).toRingHom I) = I
      rw [Ideal.comap_map_of_surjective (φ).toRingHom (boundaryQuotient_surjective P),← RingHom.ker_eq_comap_bot,sup_of_le_left ker]
    let y : ProjectiveSpectrum (B) := {
      asHomogeneousIdeal := J'
      isPrime := Ideal.map_isPrime_of_surjective (boundaryQuotient_surjective P) ker
      not_irrelevant_le := by
        intro irr
        apply x.not_irrelevant_le
        apply (HomogeneousIdeal.irrelevant_le _).mpr
        intro i hi z hz
        change z ∈ I
        rw [← recover]
        exact irr (HomogeneousIdeal.mem_irrelevant_of_mem (B) hi ((φ).map_mem hz)) }
    exact ⟨y,ProjectiveSpectrum.ext (HomogeneousIdeal.ext recover)⟩

/-- The preceding closed constant family is precisely the complement
of the original affine phase chart of the quadric–cubic pencil. -/
theorem quadricCubic_boundary_range (Q F : Poly k (n+1)) (v : Vec k n)
    (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3) :
    Set.range (quadricCubic Q F v hq hf).boundaryInclusion =
      (Set.range (affineChartOpenImmersion Q F v hq hf))ᶜ := by
  ext x
  rw [mem_boundaryInclusion_range]
  have eq := SetLike.ext_iff.mp (affineChartOpenImmersion_range Q F v hq hf) x
  change _ ↔ ¬ x ∈ (affineChartOpenImmersion Q F v hq hf).opensRange
  rw [eq]
  change _ ↔ ¬ ¬ _
  simp [quadricCubic]

end DimensionGrowth.Katz.ProjectivePencil
