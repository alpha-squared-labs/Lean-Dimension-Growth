/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCompactCharacterRetract
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCharacterGenerator
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalWittKernel

/-! The projector onto the actual phase sheaf, expressed by geometric
deck pullbacks on the finite direct image over the affine interior. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist EtaleCompactSections EllipticArtinSchreier Katz BettiPhaseGraph ArtinSchreierTwist.FiniteCoefficients
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A] [Nontrivial A] (r : A)
    (Λ : Type) [CommRing Λ]
local notation "et" => (finiteEtale_fibre k A r).1
local notation "V" => siteObject k r (et)
local notation "M" => ModuleCat.{0} Λ
local notation "J" => (Spec (.of A)).smallEtaleTopology
local notation "L" => (constantSheaf (V).left.smallEtaleTopology (M)).obj (ModuleCat.of Λ Λ)
local notation "D" => (etaleModuleDirectImage (V).hom Λ).obj (L)
local notation "sh" => presheafToSheaf (J) (M)

private theorem phaseFinite : IsFinite (V).hom := by
  have fin : Module.Finite A (Cover k r) := Module.Finite.of_basis (finiteEtale_fibre k A r).2.some
  exact (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap A (Cover k r)))).mpr
    (RingHom.finite_algebraMap.mpr fin)

private def directIso : permutationSheaf r (et) Λ ≅ (D) := by
  have := phaseFinite (k := k) r
  let split := finiteEtaleBasisSheets (et) (finiteEtale_fibre k A r).2.some
  let sheets := split.choose_spec.choose_spec.choose_spec
  exact permutationGeometricDirectImageIso (V) Λ split.choose_spec.choose_spec.choose sheets.choose sheets.choose_spec

/-- Pullback along the inverse geometric deck map on the finite direct image
of the constant unit sheaf. -/
def phaseInverseDeck (a : k) : (D) ⟶ (D) :=
  schemeConstantDeck (V) Λ (coverDeckSchemeIso (V) (siteDeckIso r (et) a).symm)
    (MorphismProperty.Over.w (siteDeckIso r (et) a).inv)

private theorem directIso_deck (a : k) :
    (sh).map ((freeSections Λ _).map (siteDeck k r (et) a)) ≫ (directIso (k := k) r Λ).hom =
      (directIso (k := k) r Λ).hom ≫ phaseInverseDeck r Λ a := by
  have := phaseFinite (k := k) r
  let split := finiteEtaleBasisSheets (et) (finiteEtale_fibre k A r).2.some
  let sheets := split.choose_spec.choose_spec.choose_spec
  exact permutationGeometricDirectImageIso_deck (V) Λ split.choose_spec.choose_spec.choose sheets.choose sheets.choose_spec
    (siteDeckIso r (et) a)

variable (ψ : AddChar k Λ) (unit : IsUnit (Fintype.card k : Λ))
local notation "χ" => characterSheaf r (et) ψ
local notation "c" => (↑(unit.unit⁻¹) : Λ)
local notation "d" => directIso (k := k) r Λ
local notation "s" => normalizedCharacterRetract r (et) ψ unit

/-- The actual phase sheaf is a retract of the finite scheme direct image. -/
def phaseDirectRetract : Retract (χ) (D) := (s).trans (Retract.ofIso (d))

/-- Its projector on the finite scheme direct image is the normalized
character-weighted sum of the inverse geometric deck pullbacks. -/
theorem phaseDirectRetract_projector :
    (phaseDirectRetract r Λ ψ unit).r ≫ (phaseDirectRetract r Λ ψ unit).i =
      (c) • ∑ a : k, ψ a • phaseInverseDeck r Λ a := by
  have proj : (s).r ≫ (s).i = (c) • (sh).map (normEnd r (et) ψ) := by
    change (sh).map ((c) • factorThruImage _) ≫ (sh).map (image.ι _) = _
    rw [← Functor.map_comp,Linear.smul_comp,image.fac,Functor.map_smul]
  have intertwine : (sh).map (normEnd r (et) ψ) ≫ (d).hom = (d).hom ≫ ∑ a : k, ψ a • phaseInverseDeck r Λ a := by
    simp only [normEnd,Functor.map_sum,Functor.map_smul,Preadditive.sum_comp,Preadditive.comp_sum,
      Linear.smul_comp,Linear.comp_smul,directIso_deck]
  change ((d).inv ≫ (s).r) ≫ (s).i ≫ (d).hom = _
  rw [Category.assoc,← Category.assoc (s).r,proj,Linear.smul_comp,intertwine,Linear.comp_smul,
    Iso.inv_hom_id_assoc]

private theorem retractZero {C : Type*} [Category* C] [HasZeroMorphisms C] {X₀ Y₀ : C} (ret : Retract X₀ Y₀)
    (zero : ret.r ≫ ret.i = 0) : IsZero X₀ := by
  apply (IsZero.iff_id_eq_zero _).mpr
  calc
    𝟙 _ = (ret.i ≫ ret.r) ≫ (ret.i ≫ ret.r) := by rw [ret.retract,Category.id_comp]
    _ = ret.i ≫ (ret.r ≫ ret.i) ≫ ret.r := by simp only [Category.assoc]
    _ = 0 := by rw [zero,zero_comp,comp_zero]

include unit
/-- Any linear realization, including a linear cohomological stalk functor,
annihilates the interior phase exactly when its geometric deck sum is zero. -/
theorem phaseDirectImage_zero_iff {C : Type*} [Category* C] [Preadditive C] [Linear Λ C]
    (F : Sheaf (J) (M) ⥤ C) [F.Additive] [F.Linear Λ] :
    IsZero (F.obj (χ)) ↔ ∑ a : k, ψ a • F.map (phaseInverseDeck r Λ a) = 0 := by
  let ret := (phaseDirectRetract r Λ ψ unit).map F
  have pr := congrArg F.map (phaseDirectRetract_projector r Λ ψ unit)
  simp only [Functor.map_comp,Functor.map_smul,Functor.map_sum] at pr
  change ret.r ≫ ret.i = (c) • ∑ a : k, ψ a • F.map (phaseInverseDeck r Λ a) at pr
  constructor
  · intro zero
    rw [zero.eq_of_tgt ret.r 0,zero_comp] at pr
    have eq := congrArg ((Fintype.card k : Λ) • ·) pr.symm
    have cancel : (Fintype.card k : Λ) * (c) = 1 := by simpa only [unit.unit_spec] using unit.unit.mul_inv
    simpa only [smul_smul,cancel,one_smul,smul_zero] using eq
  · intro zero
    rw [zero,smul_zero] at pr
    exact retractZero ret pr

/-- Trivial geometric deck action kills the realized phase for a zero-sum
character, even if the target and realization are only additive. -/
theorem phaseDirectImage_zero_of_fixed {C : Type*} [Category* C] [Preadditive C]
    (F : Sheaf (J) (M) ⥤ C) [F.Additive] (fixed : ∀ a : k, F.map (phaseInverseDeck r Λ a) = 𝟙 _)
    (sum_zero : ∑ a : k, ψ a = 0) : IsZero (F.obj (χ)) := by
  let norm := ∑ a : k, ψ a • phaseInverseDeck r Λ a
  have term (a : k) : F.map (ψ a • phaseInverseDeck r Λ a) = F.map (ψ a • 𝟙 (D)) := by
    have fac : ψ a • phaseInverseDeck r Λ a = (ψ a • 𝟙 (D)) ≫ phaseInverseDeck r Λ a := by
      rw [Linear.smul_comp,Category.id_comp]
    rw [fac,Functor.map_comp,fixed,Category.comp_id]
  have zero : F.map norm = 0 := by
    calc
      _ = ∑ a : k, F.map (ψ a • 𝟙 (D)) := by simp only [norm,Functor.map_sum,term]
      _ = F.map ((∑ a : k, ψ a) • 𝟙 (D)) := by rw [Finset.sum_smul, F.map_sum]
      _ = _ := by rw [sum_zero,zero_smul,F.map_zero]
  apply retractZero ((phaseDirectRetract r Λ ψ unit).map F)
  change F.map _ ≫ F.map _ = _
  rw [← F.map_comp,phaseDirectRetract_projector]
  change F.map ((c) • norm) = 0
  rw [show (c) • norm = ((c) • 𝟙 (D)) ≫ norm by rw [Linear.smul_comp,Category.id_comp],
    F.map_comp,zero,comp_zero]

omit unit in
/-- At every positive precision of the original binary order, any additive
realization on which the geometric deck maps act trivially kills the phase
belonging to the specified nontrivial complex character. -/
theorem originalPhaseDirectImage_zero_of_fixed {ι : Coeff →+* ℂ} {θ : AddChar k ℂ}
    (lattice : FiniteCharacterResidue ι θ) (odd : ringChar k ≠ 2) (nt : θ ≠ 1) (n : ℕ)
    {C : Type*} [Category* C] [Preadditive C]
    (F : Sheaf (J) (ModuleCat.{0} (characterOrderLevel ι θ (n+1))) ⥤ C)
    [F.Additive] (fixed : ∀ a : k, F.map (phaseInverseDeck r _ a) = 𝟙 _) :
    IsZero (F.obj (characterSheaf r (et) (originalOrderCharacter ι θ n))) :=
  phaseDirectImage_zero_of_fixed r _ _ (originalOrder_cardUnit lattice odd n) F fixed
    (originalOrderCharacter_sum lattice odd nt n)

end DimensionGrowth.Fourier
