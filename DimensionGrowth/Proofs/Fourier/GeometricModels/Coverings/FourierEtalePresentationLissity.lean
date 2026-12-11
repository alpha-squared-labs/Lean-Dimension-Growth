/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierEtalePresentationModels
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericallyEtaleCut
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteFreeTableLissity

/-! The residual uniform lissity test after removing bounded principal
opens with finite étale phase charts, including charts obtained from a
nonfinite integral étale presentation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier FiniteParameterChart
set_option autoImplicit false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {p n b t : ℕ}

/-- A signed chart for the original fibres, functions and ground-field
constants. Finiteness is required only on this principal open. -/
inductive FiniteEtalePhaseChart (A : Phase k p n) (I : Ideal (Poly (Alg k) p)) (D : Poly (Alg k) p) : Prop where
  | ofAffine (V : Type) [CommRing V] [Nontrivial V] [Algebra (Localization.Away (Ideal.Quotient.mk I D)) V]
      [Algebra k V] [IsFinite (Spec.algebraMap (Localization.Away (Ideal.Quotient.mk I D)) V)]
      [Etale (Spec.algebraMap (Localization.Away (Ideal.Quotient.mk I D)) V)] (r u : V) (unit : IsUnit u)
      (chart : ∀ z : points I D, ∃ v : algebraPoints I D V z ≃ A.domain z.val,
        ∀ x, read I D V z x r = A.value z.val (v x).val ∧ read I D V z x u = A.unit z.val (v x).val ∧
          ∀ a : k, read I D V z x (algebraMap k V a) = algebraMap k (Alg k) a) : FiniteEtalePhaseChart A I D

variable (base : EtaleData) (ι : Coeff →+* ℂ)
local notation "E" => base.withGeometricRanks ι

/-- The fixed integral presentation determines one bounded cut on which
any affine cartesian presentation matching the phase produces the chart
used in the remaining-tests predicate. -/
theorem etalePresentation_phaseChart {R : Type} [CommRing R] {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of R)) [Etale f] {m : ℕ} (gen : Fin m → R)
    (surj : Function.Surjective (aeval (R:=ℤ) gen)) (b : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n)
      (I : Ideal (Poly (Alg k) p)) [I.IsPrime] (θ : R →+* (Poly (Alg k) p ⧸ I)) (z : Fin m → Poly (Alg k) p),
      (∀ j, Ideal.Quotient.mk I (z j) = θ (gen j)) → (∀ j, (z j).totalDegree ≤ b) →
      ∃ D : Poly (Alg k) p, D ∉ I ∧ D.totalDegree ≤ N ∧
        ∀ (V : Type) [CommRing V] [Nontrivial V] [Algebra (Localization.Away (Ideal.Quotient.mk I D)) V] [Algebra k V]
          (a : Spec (.of V) ⟶ X), IsPullback (Spec.algebraMap (Localization.Away (Ideal.Quotient.mk I D)) V)
            a (etaleComponentMap I θ D) f → ∀ r u : V, IsUnit u →
          (∀ z : points I D, ∃ v : algebraPoints I D V z ≃ A.domain z.val,
            ∀ x, read I D V z x r = A.value z.val (v x).val ∧ read I D V z x u = A.unit z.val (v x).val ∧
              ∀ a : k, read I D V z x (algebraMap k V a) = algebraMap k (Alg k) a) → FiniteEtalePhaseChart A I D := by
  obtain ⟨N,on⟩ := etalePresentation_affineCut f gen surj b
  refine ⟨N,fun k _ _ p n A I _ θ z lifts cap ↦ ?_⟩
  obtain ⟨D,nz,deg,finite⟩ := on (Alg k) p I θ z lifts cap
  refine ⟨D,nz,deg,?_⟩
  intro V _ _ _ _ a square r u unit chart
  obtain ⟨fin,et⟩ := finite _ a square
  exact .ofAffine V r u unit chart

/-- The component complexity and cutoff degree budgets are fixed separately
from the algebra, its presentation and the finite arithmetic field. -/
def coveredEtalePresentation (A : Phase k p n) (C : Set (Vec (Alg k) p)) (ψ : AddChar k ℂ) (i t : ℕ) : Prop :=
  let I := vanishingIdeal (Alg k) C
  complexity C t ∧ ∃ D : Poly (Alg k) p, D ∉ I ∧ D.totalDegree ≤ t ∧
    FiniteEtalePhaseChart A I D ∧ (E).lisse A ψ i (points I D)

/-- The finite positive-degree and finite-table exclusions remain in force.
The additional case only requires a bounded principal cutoff with a finite
étale signed chart and the comparison with the shared lissity predicate. -/
def RemainingIntegralEtaleGenericLisseModels (budget : ℕ → ℕ → ℕ := fun b c ↦ b+c+1) : Prop :=
  ∀ b c (p n : Fin (b+1)) (s : IntegralPhaseFormats b),
    ∃ u, ∀ (k : Type) [Field k] [Fintype k]
      (θ : MvPolynomial (PhaseParameterVariables p.val n.val b s) ℤ →+* Alg k)
      (A : Phase k p.val n.val) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (size : A.bounded b),
      IntegralPatternPresentsPhase A s θ → ψ ≠ 1 → ∀ i e (S C : Set (Vec (Alg k) p.val)),
      complexity S c → affineDim S = ↑(e : ℕ) → ∀ top : topComponent S C e,
      ¬ coveredFinitePositive base ι A size odd top ψ i c →
      ¬ coveredFiniteTable base ι A C ψ i (budget b c) →
      ¬ coveredEtalePresentation base ι A C ψ i (budget b c) →
      ∃ U, complexity U u ∧ Nonempty (LisseStalkModel (E) A ψ i U) ∧ dimAtMost (C \ U) ((e:ℤ)-1)

/-- Exact reduction of the original Fourier generic lissity test, with an
arbitrary budget chosen before the characteristic and the arithmetic field. -/
theorem genericLisseModels_iff_remainingEtalePresentations (budget : ℕ → ℕ → ℕ := fun b c ↦ b+c+1) :
    GenericLisseModels (E) ↔ RemainingIntegralEtaleGenericLisseModels base ι budget := by
  rw [genericLisseModels_iff_remainingIntegralTableFormats base ι budget]
  constructor
  · intro all b c p n s
    obtain ⟨u,on⟩ := all b c p n s
    exact ⟨u,fun k _ _ θ A ψ odd size pres non i e S C cx dim top nf nt _ ↦
      on k θ A ψ odd size pres non i e S C cx dim top nf nt⟩
  · intro rest b c p n s
    obtain ⟨u,on⟩ := rest b c p n s
    let t := budget b c
    let h := b+(t+1)+1
    refine ⟨max u (t+h+t*h),fun k _ _ θ A ψ odd size pres non i e S C cx dim top nf nt ↦ ?_⟩
    by_cases he : coveredEtalePresentation base ι A C ψ i t
    · obtain ⟨bound,D,nz,deg,chart,seed⟩ := he
      let I := vanishingIdeal (Alg k) C
      have closed : zeroLocus (Alg k) I = C := top.1
      let : I.IsPrime := top.2.1
      have le : p.val+(t+1)+1 ≤ h := by dsimp [h]; have := p.isLt; omega
      have cx' := points_complexity I D (closed ▸ bound) deg
      have low := points_dimension I D (closed ▸ top.2.2.1) nz
      refine ⟨points I D,cx'.enlarge ((Nat.add_le_add (Nat.add_le_add_left le t)
        (Nat.mul_le_mul_left t le)).trans (le_max_right ..)),?_,by simpa only [closed] using low⟩
      cases chart with
      | ofAffine V r v unit labelled =>
        exact finiteEtaleChart_stalkModels I D nz V A size odd r v unit labelled base ι ψ i seed
    · obtain ⟨U,cu,model,low⟩ := on k θ A ψ odd size pres non i e S C cx dim top nf nt he
      exact ⟨U,cu.enlarge (le_max_left ..),model,low⟩

end DimensionGrowth.Fourier
