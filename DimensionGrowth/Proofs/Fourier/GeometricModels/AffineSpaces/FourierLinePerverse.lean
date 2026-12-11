/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierLineConstructibleHeart
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierLinePerverseSupport
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalWittKernel
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositeDegreeVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformFirstCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformConstructible

/-! Preservation of the middle-perverse sheaf conditions on a smooth curve
by the normalized Fourier–Deligne transform of the affine line. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated AlgebraicGeometry
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard fourierTransformCommShift isTriangulated_fourierTransform
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
variable (k Λ : Type) [Field k] [Fintype k] [CommRing Λ] [Finite Λ]
    (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (affineLineStructureMap k)))
local notation "A₀" => EtaleModules.{0,0} Λ (Spec (.of (Polynomial k)))
local notation "D₀" => DerivedCategory.Plus (A₀)
local notation "Φ" => fourierTransform k Λ ψ B o j
local notation "N" => normalizedLineTransform k Λ ψ B o j
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i

/-- The middle-perverse condition for a constructible complex on a smooth
curve: ordinary cohomology is in degrees -1 and 0, degree zero is punctual
and degree -1 has no punctual subsheaf. -/
structure linePerverse (X : D₀) : Prop where
  constructible : ∀ q, IsConstructibleEtaleModule Λ ((H q).obj X)
  lower : X.IsGE (-1)
  upper : lineUpperSupport k Λ X
  negative : noPunctualSubsheaf k Λ ((H (-1)).obj X)

private theorem normalizedLine_lowerBound (X : D₀) (hX : linePerverse k Λ X) :
    ((N).obj X).IsGE (-1) := by
  have hi : X.IsLE ((-1:ℤ)+1) := (DerivedCategory.Plus.isLE_iff ..).mpr (fun i h ↦ hX.upper.1 i (by omega))
  apply (DerivedCategory.Plus.isGE_iff ..).mpr
  intro i low
  refine IsZero.of_iso ?_ (lineNormalizedHomology k Λ ψ B o j X i)
  let G := (Φ) ⋙ DerivedCategory.Plus.ι
  apply Stacks.CompositeDegreeVanishing.isZero_homology_map_obj_of_bounded G (1+i) (-1) 1 X hX.lower hi
  intro q l u
  obtain ⟨eq⟩ := Stacks.DerivedCategoryPlus.nonempty_homology_map_singleFunctor_iso (Φ) q (1+i) (1+i-q)
    (by omega) ((H q).obj X)
  refine IsZero.of_iso ?_ eq
  by_cases b : i = -2 ∧ q = -1
  · obtain ⟨rfl,rfl⟩ := b
    exact lineFourierZero_of_noPunctual k Λ ψ B o j _ (hX.constructible _) hX.negative
  · exact isZero_homology_fourierTransform_of_neg k Λ ψ B o j _ _ (by omega)

variable (jQ : CompactificationOf (Over.mk (tripleProduct₂₃ (affineLineStructureMap k)
  (affineLineStructureMap k) (affineLineStructureMap k) ≫ pullback.snd (affineLineStructureMap k) (affineLineStructureMap k))))

include jQ in
/-- The actual normalized Fourier integral preserves all middle-perverse
conditions on the affine line over a finite field, at finite coefficients. -/
theorem normalizedLine_preservesPerverse (zeroSum : ∑ a : k, ψ a = 0) (unit : IsUnit (Fintype.card k : Λ))
    (X : D₀) (hX : linePerverse k Λ X) : linePerverse k Λ ((N).obj X) := by
  let Y := (N).obj X
  have : X.IsGE (-1) := hX.lower
  have : X.IsLE ((-1:ℤ)+1) := (DerivedCategory.Plus.isLE_iff ..).mpr (fun i h ↦ hX.upper.1 i (by omega))
  have lo : Y.IsGE (-1) := normalizedLine_lowerBound k Λ ψ B o j X hX
  have upper := normalizedLine_upperSupport k Λ ψ B o j X (-1) 1 hX.lower (by assumption)
    zeroSum unit hX.upper (hX.constructible _)
  have hi : Y.IsLE ((-1:ℤ)+1) := (DerivedCategory.Plus.isLE_iff ..).mpr (fun i h ↦ upper.1 i (by omega))
  have hc := normalizedLine_twoDegreeConstructible k Λ ψ B o j X hX.constructible
  refine ⟨hc,lo,upper,?_⟩
  intro P ι mono punkt
  apply isZero_of_mono_of_isZero_homology_zero_fourierTransform k Λ ψ B o zeroSum unit j jQ ι punkt
    (finite_globalSections_inverseImage_of_isConstructible Λ (hc (-1)))
  have square := normalizedLineSquare_vanishes k Λ ψ B o j jQ zeroSum unit X (-1) 1 hX.lower (by assumption)
    (fun q _ _ ↦ hX.constructible q) (-2) (DerivedCategory.Plus.isZero_homology_of_isGE X (-1) (-2) (by decide))
  have sy : IsZero ((H (-1)).obj ((Φ).obj Y)) := square.of_iso (((H 0).shiftIso (1:ℤ) (-2) (-1) (by decide)).app ((Φ).obj Y)).symm
  obtain ⟨M,Q,f,g,h,dist,⟨eM⟩,_⟩ := Stacks.DerivedCategoryPlus.exists_distTriang_singleFunctor_of_isGE_of_isLE Y (-1)
  have mapped := (Φ).map_distinguished _ dist
  have ex := (H 0).homologySequence_exact₁ _ mapped (-2) (-1) (by decide)
  obtain ⟨eQ⟩ := Stacks.DerivedCategoryPlus.nonempty_homology_map_singleFunctor_iso (Φ) ((-1:ℤ)+1) (-2) (-2) (by decide) Q
  have zQ := (isZero_homology_fourierTransform_of_neg k Λ ψ B o j Q (-2) (by decide)).of_iso eQ
  have zM := ex.isZero_X₂ (zQ.eq_of_src _ _) (sy.eq_of_tgt _ _)
  obtain ⟨iso⟩ := Stacks.DerivedCategoryPlus.nonempty_homology_map_singleFunctor_iso (Φ) (-1) (-1) 0 (by decide) M
  exact zM.of_iso (((H 0).mapIso ((Φ).mapIso ((DerivedCategory.Plus.singleFunctor (A₀) 0).mapIso eM.symm))) ≪≫ iso.symm)

open EllipticArtinSchreier BettiPhaseGraph Katz

include jQ in
/-- The finite middle-perverse condition is preserved at every positive
precision in the original binary coefficient order of the complex character. -/
theorem normalizedOriginalOrderLine_preservesPerverse
    (ι : Coeff →+* ℂ) (χ : AddChar k ℂ) (odd : ringChar k ≠ 2) (nt : χ ≠ 1) (r : ℕ)
    (X : DerivedCategory.Plus (EtaleModules.{0,0} (characterOrderLevel ι χ (r+1)) (Spec (.of (Polynomial k)))))
    (hX : linePerverse k (characterOrderLevel ι χ (r+1)) X) :
    linePerverse k (characterOrderLevel ι χ (r+1))
      ((normalizedLineTransform k (characterOrderLevel ι χ (r+1)) (originalOrderCharacter ι χ r) B
        (fourierOriginLift k) j).obj X) := by
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let c := finiteCharacterResidue ι χ
  exact normalizedLine_preservesPerverse k _ (originalOrderCharacter ι χ r) B (fourierOriginLift k)
    j jQ (originalOrderCharacter_sum c odd nt r) (originalOrder_cardUnit c odd r) X hX

end DimensionGrowth.Fourier
