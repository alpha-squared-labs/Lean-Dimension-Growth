/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineSurfaceBound

/-! Closed-fibre comparison on proper schemes with a two-affine cover,
including finite models of the projective line over an arbitrary ring. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open Stacks.EtaleCohomology EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 80000

/-- On a proper scheme over a henselian local ring two affine opens suffice for
closed-fibre comparison in every degree, for any fixed positive exponent. -/
theorem fourierProperTwoAffine_closedComparison (R : Type) [CommRing R] [HenselianLocalRing R]
    {Y : Scheme.{0}} (p : Y ⟶ Spec (.of R)) [IsProper p] (U V : Y.Opens)
    (cover : U ⊔ V = ⊤) (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (m : ℕ) [NeZero m] (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{1}) (ann : m • 𝟙 F = 0) (q : ℕ) :
    Function.Bijective (etaleCohomologyRestrictionMap.{0,0,1} (closedFibreInclusion R p) F q) := by
  apply bijective_etaleCohomologyRestrictionMap_closedFibre_of_injective R p m _ q F
    (by simpa only [natCast_zsmul] using ann)
  intro I inj n pos
  by_cases one : n = 1
  · subst n
    apply subsingleton_H_one_closedFibre_of_injective_of_finiteEtaleLift R p m _ I
    apply fourierClosedFibre_finiteEtaleEquivalence_of_coverLifting
    intro T f _ _
    exact fourierClosedFibre_modelLifting_of_properSpecialization properHenselianFiniteEtaleEquivalence R p f
  · have : IsSeparated (terminal.from Y) := by
      rw [← terminal.comp_from p]
      infer_instance
    have : IsClosedImmersion (pullback.diagonal (terminal.from Y)) := IsSeparated.isClosedImmersion_diagonal
    have : IsClosedImmersion (closedFibreInclusion R p) := isClosedImmersion_closedFibreInclusion R p
    exact fourierClosedImmersion_twoAffine_injective _ U V cover hu hv (hu.inf hv) m I n (by omega)

variable (A : Type) [CommRing A]
local notation "g" => (projectiveLine A ↘ Spec (CommRingCat.of A))
local notation "X₀" => (projectiveLineXChart A).opensRange
local notation "X₁" => (projectiveLineYChart A).opensRange

/-- The two polynomial charts cover the relative projective line over any ring. -/
theorem fourierRelativeLine_chartCover : (X₀) ⊔ (X₁) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨⟨i⟩,y,hy⟩ := (projectiveLineGluingData A).ι_jointly_surjective z
  cases i with
  | false => exact Or.inl ⟨y,hy⟩
  | true => exact Or.inr ⟨y,hy⟩

variable {T : Scheme.{0}} (t : T ⟶ projectiveLine A) [IsFinite t]
local instance lineModel_isProper : IsProper (t ≫ (g)) := by
  have : IsProper (g) := projectiveLine_isProper_inst A
  infer_instance

variable (R : Type) [CommRing R] [HenselianLocalRing R] (b : Spec (.of R) ⟶ Spec (.of A))
local notation "Y" => pullback b (t ≫ (g))
local notation "p" => pullback.fst b (t ≫ (g))
local notation "v" => pullback.snd b (t ≫ (g)) ≫ t

/-- A finite model of the relative line satisfies closed-fibre comparison after
any henselian local base change, without a dimension or characteristic assumption on the base. -/
theorem fourierRelativeLine_finiteModelComparison (m : ℕ) [NeZero m]
    (F : Sheaf (Y).smallEtaleTopology AddCommGrpCat.{1}) (ann : m • 𝟙 F = 0) (q : ℕ) :
    Function.Bijective (etaleCohomologyRestrictionMap.{0,0,1} (closedFibreInclusion R (p)) F q) := by
  have : IsProper (p) := MorphismProperty.pullback_fst _ _ (lineModel_isProper A t)
  have : IsAffineHom (pullback.snd b (t ≫ (g))) :=
    MorphismProperty.pullback_snd _ _ (isAffineHom_of_isAffine b)
  let U := (v) ⁻¹ᵁ (X₀)
  let V := (v) ⁻¹ᵁ (X₁)
  have cover : U ⊔ V = ⊤ := by
    change (v) ⁻¹ᵁ ((X₀) ⊔ (X₁)) = ⊤
    rw [fourierRelativeLine_chartCover]
    rfl
  exact fourierProperTwoAffine_closedComparison R (p) U V cover
    ((isAffineOpen_opensRange (projectiveLineXChart A)).preimage (v))
    ((isAffineOpen_opensRange (projectiveLineYChart A)).preimage (v)) m F ann q

end DimensionGrowth
