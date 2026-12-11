/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseAxisCompact

/-! All geometric line sections of the actual marked charts of the Fourier
family, with the original restricted phase and a single characteristic bound. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist

/-- Properties of one residue field of the generic line fibre with its actual
phase. The affine normalization supplies an integral model for every branch. -/
def FourierAxisPrimeGroups (k Ω E : Type) [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
    [Field E] [Algebra (RatFunc Ω) E] (phase : E) : Prop :=
  IsDomain (Cover k phase) ∧
    (∀ (V : Type) [CommRing V] [IsDomain V] [Algebra Ω V] [Algebra.FiniteType Ω V]
      [Algebra k V] [IsScalarTower k Ω V], ringKrullDim V = 1 → ∀ (i : V →+* E),
        Function.Injective i → ∀ r, i r = phase → ∀ M : TauCeti.Compactification (Spec.algebraMap Ω V),
          FourierCurveTopGroups (k := k) r M.j) ∧
    MarkedLineNormalizationGroups k Ω E

theorem fourierAxisPrimeGroups_of_coordinate {k Ω E : Type} [Field k] [Fintype k] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] [Field E] [Algebra (RatFunc Ω) E] [FiniteDimensional (RatFunc Ω) E]
    (odd : ringChar k ≠ 2) (small : Module.finrank (RatFunc Ω) E < ringChar k) (phase : E)
    (value : phase = algebraMap (RatFunc Ω) E RatFunc.X) : FourierAxisPrimeGroups k Ω E phase := by
  have nd := Nat.not_dvd_of_pos_of_lt (Module.finrank_pos (R := RatFunc Ω) (M := E)) small
  refine ⟨markedLine_coverDomain (k := k) (K := Ω) (RingHom.id E) Function.injective_id phase value nd,
    ?_,markedLine_normalization_topGroups (k := k) (Ω := Ω) (E := E) odd small⟩
  intro V _ _ _ _ _ _ dim i inj r hr M
  exact markedLine_integralCurve_topGroups (k := k) (Ω := Ω) (E := E) odd nd dim i inj r (hr.trans value) M

/-- The field point of the base is evaluated at the free coordinate and the
chosen geometric constants. The phase comes from the original affine source. -/
def FourierPhaseAxisSections {k : Type} [Field k] [Fintype k] {n e : ℕ}
    (C : Set (Vec (Alg k) n)) (P : Poly (Alg k) n)
    (y : Fin e → Poly (Alg k) n) (t : Fin e) (g : Poly (Alg k) e) : Prop :=
  let A := fourierComponentRing C
  let q := Ideal.Quotient.mkₐ (Alg k) (vanishingIdeal (Alg k) C)
  let φ := (MvPolynomial.aeval (R := Alg k) (q ∘ y)).toRingHom
  let R := Localization.Away g
  let B := Localization.Away (φ g)
  letI := (IsLocalization.Away.map R B φ g).toAlgebra
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (Alg k) Ω] [Algebra k Ω] [IsScalarTower k (Alg k) Ω]
    (c : Fin e → Ω) (live : phaseAxisMap t c g ≠ 0),
    letI := (phaseAxisGeneric t c g live).toAlgebra
    ∀ Q : PrimeSpectrum (RatFunc Ω ⊗[R] B),
      FourierAxisPrimeGroups k Ω Q.asIdeal.ResidueField
        (algebraMap _ Q.asIdeal.ResidueField (Algebra.TensorProduct.includeRight (R := R) (A := RatFunc Ω)
          (algebraMap A B (q P))))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem FourierPhaseProjectionChartData.axisSections {k : Type} [Field k] [Fintype k] {n e N : ℕ}
    {S C : Set (Vec (Alg k) n)} {P : Poly (Alg k) n} {prime : (vanishingIdeal (Alg k) C).IsPrime}
    {y : Fin e → Poly (Alg k) n} {t : Fin e} {g : Poly (Alg k) e}
    (chart : FourierPhaseProjectionChartData S C P e N prime y t g) (odd : ringChar k ≠ 2)
    (high : N < ringChar k) : FourierPhaseAxisSections C P y t g := by
  have := prime
  let A := fourierComponentRing C
  let q := Ideal.Quotient.mkₐ (Alg k) (vanishingIdeal (Alg k) C)
  let φ := (MvPolynomial.aeval (R := Alg k) (q ∘ y)).toRingHom
  let R := Localization.Away g
  let B := Localization.Away (φ g)
  let f := IsLocalization.Away.map R B φ g
  let := f.toAlgebra
  obtain ⟨mark,_,_,_,_,bound,rank,_,fin,_,_⟩ := chart
  have : Module.Finite R B := (IsFinite.SpecMap_iff _).mp fin
  dsimp only [FourierPhaseAxisSections]
  intro Ω _ _ _ _ _ c live
  let := (phaseAxisGeneric t c g live).toAlgebra
  intro Q
  let E := Q.asIdeal.ResidueField
  obtain ⟨fd,le⟩ := finiteFibre_residueDegree (L := RatFunc Ω) Q
  have small : Module.finrank (RatFunc Ω) E < ringChar k :=
    (le.trans ((rank (RatFunc Ω)).le.trans bound)).trans_lt high
  apply fourierAxisPrimeGroups_of_coordinate (Ω := Ω) odd small
  have value := phaseAxis_genericPrime_value (q ∘ y) t c g live Q
  simpa only [Function.comp_apply,mark] using value

/-- One cutoff controls the actual source charts and all parallel phase-line
sections on every top component of every nonexceptional geometric fibre. -/
theorem fourier_uniformOriginalPhaseAxisSections (b : ℕ) :
    ∃ N, ∀ (k : Type) [Field k] [Fintype k], N < ringChar k →
      ∀ (p n m : ℕ) (T : Twists k p n m), T.size b → ∀ z w (e : ℕ), 0 < e →
        affineDim (T.domain z) = e → w ∉ T.levelExceptions e z →
        ∀ C (top : topComponent (T.domain z) C e), ∃ y t g,
          FourierPhaseProjectionChartData (T.domain z) C (T.phasePolynomial z w) e N top.2.1 y t g ∧
          FourierPhaseAxisSections C (T.phasePolynomial z w) y t g := by
  obtain ⟨d,charts⟩ := fourier_uniformPhaseProjectionCharts b
  refine ⟨max 2 d,?_⟩
  intro k _ _ high p n m T size z w e pos dim out C top
  obtain ⟨y,t,g,h⟩ := charts k ((le_max_right ..).trans_lt high) p n m T size z w e pos dim out C top
  have odd : ringChar k ≠ 2 := ne_of_gt ((le_max_left ..).trans_lt high)
  refine ⟨y,t,g,?_,FourierPhaseProjectionChartData.axisSections (prime := top.2.1) (N := d) h odd ((le_max_right ..).trans_lt high)⟩
  obtain ⟨mark,coords,ng,ind,finite,bound,rest⟩ := h
  exact ⟨mark,coords,ng,ind,finite,bound.trans (le_max_right ..),rest⟩

end DimensionGrowth
