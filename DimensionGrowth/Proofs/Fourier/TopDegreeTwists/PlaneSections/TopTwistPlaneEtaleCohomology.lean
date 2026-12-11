/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneParameter
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistCurveCharacterCohomology

/-! Specialization of compact top-degree vanishing to the original plane
equation over the complement of its bounded branch denominator. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial
open scoped Classical TensorProduct nonZeroDivisors
namespace DimensionGrowth.PlanePhaseCover
open ArtinSchreierTwist EtaleCompactSections
variable {K : Type} [Field K] (G : Poly K 2)

def presentation : CoordinateRing G ≃+* AdjoinRoot (iterated K G) :=
  Ideal.quotientEquiv _ _ (iterated K) (by rw [Ideal.map_span,Set.image_singleton]; rfl)

theorem presentation_phase : presentation G (coordinate G 1) =
    AdjoinRoot.of (iterated K G) Polynomial.X := by
  change AdjoinRoot.mk _ (iterated K (MvPolynomial.X 1)) = _
  rw [iterated_last, AdjoinRoot.mk_C]

abbrev parameterChart :=
  Localization.Away (denominator (iterated K G)) ⊗[K[X]] AdjoinRoot (iterated K G)
abbrev parameterBase := Localization.Away (denominator (iterated K G))
def phaseOnChart : parameterChart G :=
  algebraMap (parameterBase G) (parameterChart G) (algebraMap K[X] (parameterBase G) Polynomial.X)
abbrev projection : Spec (.of (parameterChart G)) ⟶ parameterOpen (denominator (iterated K G)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (parameterBase G) (parameterChart G)))

set_option quotPrecheck false
local notation "f" => iterated K G
local notation "D" => denominator f
local notation "R" => AdjoinRoot f
local notation "S" => parameterBase G
local notation "A" => parameterChart G
local notation "π" => projection G
local notation "Y" => coordinate G 1
local notation "t" => phaseOnChart G

private def chart_ringEquiv : A ≃ₐ[S] AdjoinRoot ((f).map (algebraMap K[X] S)) := by
  let e := Algebra.TensorProduct.rid K[X] S S
  apply EllipticHalving.adjoinChartEquiv e
  apply congrArg (fun h ↦ (f).map h)
  exact RingHom.ext fun x ↦ EllipticHalving.baseChartRingMap_algebraMap e x

theorem projection_finite_etale (pos : 0 < (f).natDegree) (nz : D ≠ 0) :
    IsFinite π ∧ Etale π := by
  obtain ⟨fin, et⟩ := finiteEtale_invert_denominator pos nz
  let : Module.Finite S A := Module.Finite.equiv (chart_ringEquiv G).symm.toLinearEquiv
  let : Algebra.Etale S A := Algebra.Etale.of_equiv (chart_ringEquiv G).symm
  exact ⟨(IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance),
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)⟩

variable (k : Type) [Field k] [Fintype k] [Algebra k K]
private theorem chart_domains (irr : Irreducible G) (pos : 0 < G.degreeOf 0)
    (small : G.degreeOf 0 < ringChar k) (nz : D ≠ 0) : IsDomain A ∧ IsDomain (Cover k t) := by
  have irf := (MulEquiv.irreducible_iff (iterated K).toMulEquiv).mpr irr
  let : IsDomain R := AdjoinRoot.isDomain_of_prime irf.prime
  have dg := iterated_degree G
  have inj : Function.Injective (AdjoinRoot.of f) := AdjoinRoot.of.injective_of_degree_ne_zero (natDegree_pos_iff_degree_pos.mp (dg.symm ▸ pos)).ne'
  let M := Submonoid.powers (algebraMap K[X] R D)
  have good : M ≤ R⁰ := powers_le_nonZeroDivisors_of_noZeroDivisors ((map_ne_zero_iff _ inj).mpr nz)
  let : Algebra R A := Algebra.TensorProduct.rightAlgebra
  let : IsLocalization M A := IsLocalization.Away.tensorRight D S
  have : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors _ good
  refine ⟨this, ?_⟩
  let e := presentation G
  let r := AdjoinRoot.of f Polynomial.X
  let l := AdjoinRoot.mapRingEquiv e (equation k Y) (equation k r) (by
    have hy : e Y = r := presentation_phase G
    simp [equation, hy])
  let : IsDomain (Cover k Y) := cover_domain k G irr pos small
  let : IsDomain (Cover k r) := l.symm.injective.isDomain l.symm.toRingHom
  have relation : algebraMap R A r = t := by
    exact (Algebra.TensorProduct.includeRight : R →ₐ[K[X]] A).commutes Polynomial.X
  rw [←relation]
  exact integralArtinSchreier_localization k r M good A

variable [IsAlgClosed K] [NeZero (2:K)]
attribute [local instance] finiteCoverNormalization_open

omit [NeZero (2:K)] in
theorem chart_geometry (irr : Irreducible G) (large : G.totalDegree < ringChar k)
    (finite : planePhaseFinite (affinePlaneZeros G)) :
    D ≠ 0 ∧ IsFinite π ∧ Etale π ∧ IsDomain A ∧ IsDomain (Cover k t) := by
  let I := Ideal.span {G}
  let prime : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have point : (affinePlaneZeros G).Nonempty := by
    have existsZero : (MvPolynomial.zeroLocus K I).Nonempty := by
      apply Set.ne_empty_iff_nonempty.mp
      intro empty
      exact prime.ne_top ((MvPolynomial.IsPrime.vanishingIdeal_zeroLocus I).symm.trans
        (empty ▸ MvPolynomial.vanishingIdeal_empty))
    obtain ⟨x,hx⟩ := existsZero
    exact ⟨x,hx G (Ideal.mem_span_singleton_self _)⟩
  have deg := projectionDegrees k G large finite point
  have dg := iterated_degree G
  have nz := denominator_ne_zero ((MulEquiv.irreducible_iff (iterated K).toMulEquiv).mpr irr)
    (dg.symm ▸ deg.1) (by change (f).natDegree < ringChar K; rw [dg, ←Algebra.ringChar_eq k K]; exact deg.2)
  obtain ⟨fin, et⟩ := projection_finite_etale G (dg.symm ▸ deg.1) nz
  obtain ⟨dom, cov⟩ := chart_domains G k irr deg.1 deg.2 nz
  exact ⟨nz,fin,et,dom,cov⟩

/-- Every nontrivial character of the original finite field has zero
actual second compact cohomology on this finite étale parameter chart
over the geometric base, with any finite coefficient field of characteristic two. -/
theorem plane_character_compactSecond (irr : Irreducible G) (large : G.totalDegree < ringChar k)
    (finite : planePhaseFinite (affinePlaneZeros G))
    {L : Type} [Field L] [Finite L] [CharP L 2] (ψ : AddChar k L) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) :
    ∃ (_ : D ≠ 0) (_ : IsFinite π) (_ : Etale π) (_ : IsDomain A) (_ : IsDomain (Cover k t)),
      Subsingleton (compactCohomology (π ≫ (parameterCompactification K D).j).toNormalization
        (characterSheaf t (finiteEtale_fibre k A t).1 ψ) 2) := by
  obtain ⟨nz,fin,et,dom,cov⟩ := chart_geometry G k irr large finite
  exact ⟨nz,fin,et,dom,cov,topTwistCurve_character_compactSecond D nz t ψ π odd nt⟩

end DimensionGrowth.PlanePhaseCover
