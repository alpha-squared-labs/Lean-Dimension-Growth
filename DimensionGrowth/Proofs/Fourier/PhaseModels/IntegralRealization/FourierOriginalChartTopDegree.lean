/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseTopDegreeComparison

/-! The smooth constant-cover input applied to the actual high-dimensional
charts of the original Fourier family. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier

/-- Vanishing of the complex specialization on a chosen compactification of
the chart, with its original phase and the actual coefficient transition maps. -/
def FourierPhaseChartAdicZero {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
    (B : Type) [CommRing B] [Algebra K B] (r : B) (e : ℕ) : Prop :=
  ∃ domain : IsDomain B, letI := domain
    letI := ((algebraMap K B).comp (algebraMap k K)).toAlgebra
    ∃ M : TauCeti.Compactification (Spec.algebraMap K B), ∀ (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ), ψ ≠ 1 →
      IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
        (limit (topTwistAdicDiagram (k := k) r M.j (2*e))))

def FourierPhaseChartTopDegree {k : Type} [Field k] [Fintype k] {n e : ℕ}
    (C : Set (Vec (Alg k) n)) (P : Poly (Alg k) n) (y : Fin e → Poly (Alg k) n)
    (g : Poly (Alg k) e) : Prop :=
  let K := Alg k
  let A := fourierComponentRing C
  let q := Ideal.Quotient.mkₐ K (vanishingIdeal K C)
  let φ := (aeval (R := K) (q ∘ y)).toRingHom
  let R := Localization.Away g
  let B := Localization.Away (φ g)
  let f := IsLocalization.Away.map R B φ g
  let s := Spec.map (CommRingCat.ofHom f) ≫ Spec.algebraMap (Poly K e) R ≫ Spec.algebraMap K (Poly K e)
  letI := (Spec.preimage s).hom.toAlgebra
  FourierPhaseChartAdicZero (k := k) (K := K) B (algebraMap A B (q P)) e

theorem FourierPhaseProjectionChartData.adicTopDegree {k : Type} [Field k] [Fintype k] {n e N : ℕ}
    {S C : Set (Vec (Alg k) n)} {P : Poly (Alg k) n} {prime : (vanishingIdeal (Alg k) C).IsPrime}
    {y : Fin e → Poly (Alg k) n} {t : Fin e} {g : Poly (Alg k) e}
    (chart : FourierPhaseProjectionChartData S C P e N prime y t g)
    (odd : ringChar k ≠ 2) (degree : FourierStacksTopDegree (Alg k) e) : FourierPhaseChartTopDegree C P y g := by
  have := prime
  let K := Alg k
  let A := fourierComponentRing C
  let q := Ideal.Quotient.mkₐ K (vanishingIdeal K C)
  let φ := (aeval (R := K) (q ∘ y)).toRingHom
  let R := Localization.Away g
  let B := Localization.Away (φ g)
  let f := IsLocalization.Away.map R B φ g
  let v := Spec.map (CommRingCat.ofHom f)
  let s := v ≫ Spec.algebraMap (Poly K e) R ≫ Spec.algebraMap K (Poly K e)
  let := (Spec.preimage s).hom.toAlgebra
  let r := algebraMap A B (q P)
  have eq : Spec.algebraMap K B = s := Spec.map_preimage s
  obtain ⟨smooth,_,_,_⟩ := chart.smoothCover
  obtain ⟨_,_,_,_,_,_,_,nz,_,et,_,_,dom⟩ := chart
  have : IsDomain A := inferInstanceAs (IsDomain (_ ⧸ vanishingIdeal K C))
  have db : IsDomain B := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors nz)
  let := ((algebraMap K B).comp (algebraMap k K)).toAlgebra
  have : Etale v := et
  have : IsOpenImmersion (Spec.algebraMap (Poly K e) R) := IsOpenImmersion.of_isLocalization g
  have := phaseProjection_polynomialSmooth K e
  have := SmoothOfRelativeDimension.smooth e (Spec.algebraMap K (Poly K e))
  have ft : LocallyOfFiniteType (Spec.algebraMap K B) := eq ▸ inferInstanceAs (LocallyOfFiniteType s)
  have : Algebra.FiniteType K B := RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp ft)
  have : NeZero (2 : K) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr (Ring.two_ne_zero odd)⟩
  have : IsDomain (Cover k r) := dom
  have : SmoothOfRelativeDimension e (Spec.algebraMap B (Cover k r) ≫ Spec.algebraMap K B) := eq ▸ smooth
  exact ⟨db,fourierPhase_topDegree_of_stacks (k := k) (K := K) r e odd degree⟩

/-- One size-dependent characteristic bound works for every original chart
and every nontrivial complex character when the constant top input is available. -/
theorem fourier_uniformOriginalChartTopDegree (b : ℕ) :
    ∃ N, ∀ (k : Type) [Field k] [Fintype k], N < ringChar k →
      ∀ (p n m : ℕ) (T : Twists k p n m), T.size b → ∀ z w (e : ℕ), 0 < e →
        affineDim (T.domain z) = e → w ∉ T.levelExceptions e z → FourierStacksTopDegree (Alg k) e →
        ∀ C (top : topComponent (T.domain z) C e), ∃ y t g,
          FourierPhaseProjectionChartData (T.domain z) C (T.phasePolynomial z w) e N top.2.1 y t g ∧
          FourierPhaseAxisSections C (T.phasePolynomial z w) y t g ∧
          FourierPhaseChartTopDegree C (T.phasePolynomial z w) y g := by
  obtain ⟨N,h⟩ := fourier_uniformOriginalPhaseAxisSections b
  refine ⟨max 2 N,?_⟩
  intro k _ _ high p n m T size z w e pos dim out degree C top
  obtain ⟨y,t,g,chart,axis⟩ := h k ((le_max_right ..).trans_lt high) p n m T size z w e pos dim out C top
  have onChart := chart.adicTopDegree (ne_of_gt ((le_max_left ..).trans_lt high)) degree
  obtain ⟨mark,coords,ng,ind,finite,bound,rest⟩ := chart
  exact ⟨y,t,g,⟨mark,coords,ng,ind,finite,bound.trans (le_max_right ..),rest⟩,axis,onChart⟩

end DimensionGrowth
