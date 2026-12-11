/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilConstantFieldAction
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.ParameterProjectiveLineCharts
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineFieldCoordinates
public import TauCeti.AlgebraicGeometry.Pullback.SpecMap

/-! The explicit projective completion of the standard line commutes with every
field extension. Both polynomial charts give cartesian squares, including
the chart at infinity. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization Polynomial
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K Ω : Type} [Field K] [Field Ω]
local notation "grade" => MvPolynomial.homogeneousSubmodule (Fin 2)
local notation "z" F:arg => (MvPolynomial.X 0 : MvPolynomial (Fin 2) F)
private theorem zh (F : Type) [Field F] : z F ∈ grade F 1 :=
  (MvPolynomial.mem_homogeneousSubmodule ..).mpr (MvPolynomial.isHomogeneous_X F 0)

private def reverseEvalAt (s : MvPolynomial (Fin 2) Ω) (h : s = z Ω) :
    Away (grade Ω) s →+* (Polynomial Ω) :=
  Away.lift _ (reversePolynomial Ω) (h ▸ reverseCoordinateUnit Ω)

private theorem reverseEvalAt_mk {s : MvPolynomial (Fin 2) Ω} (h : s = z Ω)
    (hs : s ∈ grade Ω 1) (n : ℕ) (a : MvPolynomial (Fin 2) Ω) (ha : a ∈ grade Ω (n • 1)) :
    reverseEvalAt s h (Away.mk (grade Ω) hs n a ha) = reversePolynomial Ω a := by
  subst s
  rw [reverseEvalAt, Away.lift_mk]
  have hz : reversePolynomial Ω (z Ω) = 1 := by
    simp [reversePolynomial, swapVariables, MvPolynomial.renameEquiv_apply]
  simp [hz]

private theorem reverseChartAt_eq {s : MvPolynomial (Fin 2) Ω} (h : s = z Ω) (hs : s ∈ grade Ω 1) :
    Spec.map (CommRingCat.ofHom (reverseEvalAt s h)) ≫ Proj.awayι (grade Ω) s hs one_pos =
      reverseChart Ω := by subst s; rfl

private theorem reversePolynomial_map (i : K →+* Ω) (p : MvPolynomial (Fin 2) K) :
    reversePolynomial Ω (MvPolynomial.map i p) = (reversePolynomial K p).map i := by
  have hc (x : MvPolynomial (Fin 2) K) :
      chartPolynomial Ω (MvPolynomial.map i x) = (chartPolynomial K x).map i := by
    have h := MvPolynomial.map_aeval_eq_aeval_map (S₁ := K[X]) (S₂ := (Polynomial Ω)) i
      (Polynomial.mapRingHom i) (by ext; simp) x ![(Polynomial.X : K[X]),1]
    have coords : (fun t : Fin 2 ↦ Polynomial.mapRingHom i (![(Polynomial.X : K[X]),1] t)) =
        ![(Polynomial.X : (Polynomial Ω)),1] := by funext t; fin_cases t <;> simp
    rw [coords] at h
    exact h.symm
  change chartPolynomial Ω ((MvPolynomial.rename _ (MvPolynomial.map i p))) = _
  rw [← MvPolynomial.map_rename]
  exact hc _

/-- Change of the coefficient field fixes the inverse affine coordinate at infinity. -/
theorem projectiveFieldMap_reverseChart (i : K →+* Ω) :
    reverseChart Ω ≫ projectiveFieldMap i = affineFieldMap i ≫ reverseChart K := by
  let f := coefficientGradedMap i
  let s := f (z K)
  have h : s = z Ω := MvPolynomial.map_X ..
  have natural : (reverseEvalAt s h).comp (Away.map f (z K)) =
      (Polynomial.mapRingHom i).comp (reverseEval K) := by
    apply RingHom.ext
    intro x
    obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective (grade K) (zh K) x
    rw [RingHom.comp_apply, Away.map_mk, reverseEvalAt_mk, RingHom.comp_apply]
    exact (reversePolynomial_map i a).trans (congrArg (Polynomial.map i)
      (reverseEvalAt_mk (Ω := K) rfl (zh K) n a ha).symm)
  rw [← reverseChartAt_eq h (f.map_mem (zh K)), Category.assoc]
  change _ ≫ Proj.awayι _ _ _ _ ≫ Proj.map f _ = _
  rw [Proj.awayι_comp_map f _ one_pos (z K) (zh K), ← Category.assoc, ← Spec.map_comp]
  change _ = Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom i)) ≫ _ ≫ _
  rw [← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun t ↦ Spec.map (CommRingCat.ofHom t) ≫ _) natural

/-- The inverse image of either chart is the same chart after extending scalars. -/
theorem projectiveFieldMap_polynomialChart_cartesian (i : K →+* Ω) (b : Bool) :
    IsPullback (affineFieldMap i) (polynomialChart Ω b) (polynomialChart K b) (projectiveFieldMap i) := by
  apply IsOpenImmersion.isPullback
  · cases b
    · exact projectiveFieldMap_chart i
    · exact projectiveFieldMap_reverseChart i
  · ext x
    cases b
    · exact projectiveFieldMap_chart_mem i x
    · change projectiveFieldMap i x ∈ (reverseChart K).opensRange ↔ x ∈ (reverseChart Ω).opensRange
      simp only [reverseChart, Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι, Proj.mem_basicOpen]
      change MvPolynomial.map i (z K) ∉ x.asHomogeneousIdeal ↔ z Ω ∉ x.asHomogeneousIdeal
      rw [MvPolynomial.map_X]

/-- The binary Proj used in the standard line compactification base-changes to
the identical homogeneous-coordinate model, over an arbitrary field extension. -/
theorem projectiveFieldMap_cartesian [Algebra K Ω] :
    IsPullback (projectiveFieldMap (algebraMap K Ω)) (lineBase Ω) (lineBase K)
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) := by
  let i := algebraMap K Ω
  let cover : (Proj (grade K)).OpenCover := Scheme.Cover.mkOfCovers Bool (fun _ ↦ Spec (.of (Polynomial K)))
    (polynomialChart K) (polynomialCharts_cover K)
  apply Scheme.isPullback_of_openCover _ _ _ _ cover
  intro b
  let e := (projectiveFieldMap_polynomialChart_cartesian i b).flip.isoPullback
  have scalar (F : Type) [Field F] (c : Bool) :
      polynomialChart F c ≫ lineBase F = Spec.map (CommRingCat.ofHom (Polynomial.C : F →+* F[X])) := by
    cases c
    · exact chart_over F
    · exact reverseChart_over F
  change IsPullback (pullback.snd (projectiveFieldMap i) (polynomialChart K b))
    (pullback.fst _ _ ≫ lineBase Ω) (polynomialChart K b ≫ lineBase K) _
  rw [scalar]
  apply (TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial K Ω).of_iso e (.refl _) (.refl _) (.refl _)
  · simp [e, affineFieldMap, i]
  · simp [e, scalar]
  · simp
  · simp

end DimensionGrowth.EndpointOrthogonality
