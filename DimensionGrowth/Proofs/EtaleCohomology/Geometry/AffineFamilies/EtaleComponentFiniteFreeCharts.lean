/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleComponentSmoothCompletion
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-! Finite free coefficient algebras on both polynomial charts of the
compactified cover, including its ramified fibres. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Limits Polynomial
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual sections on a finite dominant integral cover of a
principal ideal domain form a finite free module for the structure map. -/
theorem finiteDominantPID_sections {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {X : Scheme.{0}} [IsIntegral X] (g : X ⟶ Spec (.of R)) [IsFinite g] [IsDominant g] :
    letI := ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop).hom.toAlgebra
    Module.Finite R Γ(X,⊤) ∧ Module.Free R Γ(X,⊤) := by
  let := ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop).hom.toAlgebra
  have fin : Module.Finite R Γ(X,⊤) := (RingHom.finite_algebraMap.mp
    ((RingHom.finite_respectsIso.cancel_left_isIso _ _).mpr g.finite_appTop))
  have top : Function.Injective g.appTop := by
    intro a b eq
    apply g.appLE_injective_of_isDominant ⊤ ⊤ le_rfl
    exact congrArg (X.presheaf.map (homOfLE (show ⊤ ≤ g ⁻¹ᵁ ⊤ from le_rfl)).op) eq
  have : Module.IsTorsionFree R Γ(X,⊤) := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (top.comp (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.injective)
  exact ⟨fin,inferInstance⟩

/-- Over every PID chart of the base, the entire preimage of the chart
has finite free global sections for the specified coordinate map. -/
theorem finiteCoverPIDChart_sections {C X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ C) [IsFinite π] [IsDominant π] {R : Type} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (u : Spec (.of R) ⟶ C) [IsOpenImmersion u] :
    let g := pullback.snd π u
    letI := ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop).hom.toAlgebra
    Module.Finite R Γ(pullback π u,⊤) ∧ Module.Free R Γ(pullback π u,⊤) := by
  let g := pullback.snd π u
  have surj : Surjective g := inferInstanceAs (Surjective (pullback.snd π u))
  obtain ⟨x,_⟩ := surj.1 (genericPoint (Spec (.of R)))
  have : Nonempty ↥(pullback π u : Scheme) := ⟨x⟩
  have : IsIntegral (pullback π u) := isIntegral_of_isOpenImmersion (pullback.fst π u)
  exact finiteDominantPID_sections g

/-- A finite morphism to an affine scheme is flat when its coordinate
algebra is free for the given map from the base. -/
theorem finiteChart_flat_of_free {R : Type} [CommRing R] {X : Scheme.{0}} (g : X ⟶ Spec (.of R)) [IsFinite g]
    (free : letI := ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop).hom.toAlgebra; Module.Free R Γ(X,⊤)) :
    Flat g := by
  let φ := (Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop
  let := φ.hom.toAlgebra
  have : Module.Free R Γ(X,⊤) := free
  have : Flat (Spec.map φ) := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr
    (inferInstance : Module.Flat R Γ(X,⊤)))
  have := isAffine_of_isAffineHom g
  have eq : X.isoSpec.hom ≫ Spec.map φ = g := by
    dsimp [φ]
    rw [Spec.map_comp, Scheme.isoSpec_hom_naturality_assoc, Scheme.isoSpec_Spec_hom]
    simp
  rw [← eq]
  infer_instance

namespace ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
variable (k : Type) [Field k]
local notation "ProjLine" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)

/-- Finiteness and dominance suffice for flatness on the entire binary
projective line, as witnessed on its two polynomial charts. -/
theorem finiteDominant_flat {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ ProjLine) [IsFinite π] [IsDominant π] : Flat π := by
  let cover : (ProjLine).OpenCover := Scheme.Cover.mkOfCovers Bool
    (fun _ ↦ Spec (.of (Polynomial k))) (polynomialChart k) (polynomialCharts_cover k)
  apply IsZariskiLocalAtTarget.of_openCover (P := @Flat) cover
  intro i
  change Flat (pullback.snd π (polynomialChart k i))
  exact finiteChart_flat_of_free _ (finiteCoverPIDChart_sections π (polynomialChart k i)).2

end ParameterProjectiveLine

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "c" => parameterCompactification κ (fixedSquareDiscriminant (inc m) (inc d) (inc e))

theorem modTwoProductComponent_normalization_dominant (i : (modTwoProductCurveComponents m d e).ι) :
    IsDominant (modTwoProductComponentMap m d e i ≫ (c).j).fromNormalization := by
  let v := modTwoProductComponentMap m d e i ≫ (c).j
  have : IsIntegral (c).Xbar := ParameterProjectiveLine.lineIntegral κ
  have := (modTwoProductCurveComponents m d e).integral i
  have := (modTwoProductCurveComponents m d e).etale i
  have : IsDominant v := v.isDominant_of_isOpenMap v.isOpenMap
  have : IsDominant (v.toNormalization ≫ v.fromNormalization) := by
    rw [v.toNormalization_fromNormalization]
    infer_instance
  exact IsDominant.of_comp v.toNormalization v.fromNormalization

/-- On either affine chart, the geometric component's full
normalization algebra is free over the polynomial coordinate ring. -/
theorem modTwoProductComponent_chartFiniteFree (i : (modTwoProductCurveComponents m d e).ι) (b : Bool) :
    let v := modTwoProductComponentMap m d e i ≫ (c).j
    let g := pullback.snd v.fromNormalization (ParameterProjectiveLine.polynomialChart κ b)
    letI := ((Scheme.ΓSpecIso (.of (Polynomial κ))).inv ≫ g.appTop).hom.toAlgebra
    Module.Finite (Polynomial κ) Γ(pullback v.fromNormalization (ParameterProjectiveLine.polynomialChart κ b),⊤) ∧
      Module.Free (Polynomial κ) Γ(pullback v.fromNormalization (ParameterProjectiveLine.polynomialChart κ b),⊤) := by
  let v := modTwoProductComponentMap m d e i ≫ (c).j
  have : IsIntegral v.normalization := (modTwoProductComponent_completion m d e i).1
  have : IsFinite v.fromNormalization := modTwoProductComponent_normalization_finite m d e i
  have : IsDominant v.fromNormalization := modTwoProductComponent_normalization_dominant m d e i
  have openChart : IsOpenImmersion (ParameterProjectiveLine.polynomialChart κ b) := inferInstance
  exact @finiteCoverPIDChart_sections (c).Xbar v.normalization ‹_› v.fromNormalization ‹_› ‹_› (Polynomial κ) _ _ _
    (ParameterProjectiveLine.polynomialChart κ b) openChart

/-- The map from the smooth compactified component is finite flat also
over the discriminant and the point at infinity. -/
theorem modTwoProductComponent_normalization_flat (i : (modTwoProductCurveComponents m d e).ι) :
    Flat (modTwoProductComponentMap m d e i ≫ (c).j).fromNormalization := by
  let v := modTwoProductComponentMap m d e i ≫ (c).j
  have : IsIntegral v.normalization := (modTwoProductComponent_completion m d e i).1
  have : IsFinite v.fromNormalization := modTwoProductComponent_normalization_finite m d e i
  have : IsDominant v.fromNormalization := modTwoProductComponent_normalization_dominant m d e i
  exact @ParameterProjectiveLine.finiteDominant_flat κ _ v.normalization ‹_› v.fromNormalization ‹_› ‹_›

end DimensionGrowth.FixedSquareEllipticOpen
