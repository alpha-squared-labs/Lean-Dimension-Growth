/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionArithmeticModel
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceGenericVanishingSpecialization
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionArithmeticModelSpatialCoefficients
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFiniteSpecializationPoint
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFiniteSpecializationTotalGeometry
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso

/-! The normalized projective row supplies a finite additive phase section
on the original affine coordinates, simultaneously in all degrees and at
all finite precisions. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits
open MvPolynomial Stacks.EtaleCohomology Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.ProjPolyChart
namespace DimensionGrowth.BettiPhaseGraph
open BettiIncidenceBaseChange EllipticArtinSchreier WeilDeformation GenericFlag
attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra sectionRestrictionPush sectionRestrictionSheaf
  restrictionPolyIntegrallyClosed sectionRestrictionPolyNoeth sectionRestrictionPolyFiniteType
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 40000

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
  {d D : ℕ} (s : FinitePhaseSection k D (d+1)) (j : Fin (d+1)) (e : Fin (d+1) ≃ Option (Fin d))
local notation "B" => parameterSite
local notation "ground" => s.field
local notation "Ω" => AlgebraicClosure (ground)
local notation "T" => MvPolynomial (Fin (d+1)) (Ω)
local notation "pl" R:arg t:arg => Spec.algebraMap R (Poly R t)
local notation "chart" R:arg => indexedChart j.succ (sectionAmbientIndex j (finSuccAboveEquiv j) e) R
local notation "spec" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "pmap" n:arg f:arg => MvPolynomial.map (σ:=Fin n) f
local notation "par" => (X : Fin (d+1) → T)
local notation "sec" u:arg => spec (sectionAffineMap j (finSuccAboveEquiv j) e u).toRingHom

/-- Normalized affine coordinates of an ordinary hyperplane give a good
finite additive section for the actual phase, under the projective pivot
excision theorem. -/
theorem additiveClosedSection_of_pivots (odd : ringChar k ≠ 2) (pivots : ProjectivePivotExcisionAt (Ω) d 2) :
    AdditiveClosedSection ι ψ s j e := by
  classical
  have : NeZero (2:Ω) := ⟨Ring.two_ne_zero ((Algebra.ringChar_eq k (Ω)) ▸ odd)⟩
  let a := finSuccAboveEquiv j
  let v := sec (par)
  let h := pl (T) (d+1)
  let geom := polynomialSectionTotalGeometry (Ω) (d+1) j a e (par)
  have : IsNoetherian (Spec (.of (Poly (T) (d+1)))) := geom.noetherianAmbient
  have : IsClosedImmersion v := geom.immersion
  have : IsSeparated h := geom.separated
  have : QuasiCompact h := geom.quasiCompact
  have : LocallyOfFinitePresentation h := geom.finitePresentation
  let π₀ := h ≫ Spec.algebraMap (Ω) (T)
  have : SmoothOfRelativeDimension ((d+1+d)+1) π₀ := geom.smoothAmbient
  have : SmoothOfRelativeDimension (d+1+d) (v ≫ π₀) := geom.smoothSection
  let J := affineCompactification (T) (d+1)
  let proj := projectiveIncidence (par)
  let H := incidenceComplement proj
  let jT := chart (T)
  let U := jT ⁻¹ᵁ H
  let o := U.ι
  let z := jT ∣_ H
  let χ := spec (pmap (d+1) (C : (Ω) →+* T))
  let α := spec (pmap (d+1) (algebraMap (ground) (Ω)))
  let sp := spec (pmap (d+1) (spatialParameterCoefficients (ground) (Ω) (d+1)))
  have fac : sp = χ ≫ α := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun P ↦ (map_map (algebraMap (ground) (Ω)) (C : (Ω) →+* T) P).symm
  let S := (B).obj (Spec (.of (Poly (ground) (d+1)))) (schemeSizeBelow_spec_mvPolynomial (ground) (B) (Fin (d+1)))
  let x := parameterBasepoint (ground) (MvPolynomial.eval (fun _ : Fin (d+1) ↦ (0:ground)))
  let ρ := orderPhaseRepresentation (L:=s.field) ι ψ s.phase x
  have hρ := orderPhaseRepresentation_continuous (L:=s.field) ι ψ s.phase x
  obtain ⟨M,fd,y,_,surj⟩ := oneRow_exists_closedParameter_sectionModelSurjections_of_pivots
    (adj:=sectionRestrictionPush) (shV:=sectionRestrictionSheaf) (shT:=inferInstance)
    (B) S x ρ hρ sp o (ground) v
    (incidenceComplement_range jT _ proj v (sectionAffineMap_isPullback j a e (par)).flip)
    π₀ (d+1+d) h J (chart (Ω)) jT χ (indexedChart_baseChange_isPullback j.succ (sectionAmbientIndex j a e) C).flip
    z (isPullback_morphismRestrict jT H).flip (indexedChart_structure j.succ (sectionAmbientIndex j a e) (T)).symm
    α fac pivots
  let yΩ : Fin (d+1) → Ω := fun r ↦ (y r : Ω)
  let ev := spatialParameterValue (Ω) (d+1) yΩ
  let i := sec yΩ
  let p := pl (Ω) (d+1)
  let px (t : ℕ) := spec (pmap t ev)
  have fibre (t : ℕ) : IsPullback (px t) (pl (Ω) t) (pl (T) t) (normalizedParameter (Ω) yΩ) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map ev (Fin t))).flip
  have ht : i ≫ p = pl (Ω) d := sectionAffine_structure j a e yΩ
  have hs : v ≫ h = pl (T) d := sectionAffine_structure j a e (par)
  have zsq : IsPullback (px d) (i ≫ p) (v ≫ h) (normalizedParameter (Ω) yΩ) := by rw [ht,hs]; exact fibre d
  have comm : (px d) ≫ v = i ≫ (px (d+1)) := by
    have key : ev ∘ (par) = yΩ := by
      funext r
      change aeval yΩ (X r) = yΩ r
      exact aeval_X yΩ r
    have w := (sectionAffine_baseChange j a ev e (par)).w.symm
    rw [key] at w
    exact w
  have : LocallyOfFiniteType (i ≫ p) := ht ▸ inferInstance
  have : IsSeparated (i ≫ p) := ht ▸ inferInstance
  have : QuasiCompact (i ≫ p) := ht ▸ inferInstance
  let jX := affineCompactification (Ω) (d+1)
  let jZ : CompactificationOf (Over.mk (i ≫ p)) := ht ▸ affineCompactification (Ω) d
  exact ⟨M,fd,y,jX,jZ,surj (px (d+1)) p (fibre (d+1)) jX (px d) i zsq jZ comm α
    (additive_spatial_fibre (ground) (Ω) (d+1) (d+1) yΩ)⟩

end DimensionGrowth.BettiPhaseGraph
