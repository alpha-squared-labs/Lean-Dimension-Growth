/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralGenericModels
import all DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralGenericModels
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteChartStalkModel

/-! The actual integral-format input with the generically finite
positive-degree case removed wherever the original seed recognizes the
bounded principal chart for that case. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier FiniteParameterChart

variable {k : Type} [Field k] [Fintype k] {p n b c e : ℕ}

/-- A bounded component on which finite fibres occur densely. The bound
is on the component itself. Other components of the original input remain
eligible for the residual statement. -/
structure BoundedFiniteComponent (A : Phase k p n) (C : Set (Vec (Alg k) p)) (c : ℕ) : Prop where
  bounded : complexity C c
  dense : ∀ H : Poly (Alg k) p, H ∉ vanishingIdeal (Alg k) C →
    ∃ z ∈ C, eval z H ≠ 0 ∧ (A.domain z).Finite

variable (base : EtaleData) (ι : Coeff →+* ℂ)
local notation "E" => base.withGeometricRanks ι

/-- Use the budget already proved uniformly in the arithmetic field,
component, character and degree. -/
def finitePositiveModelBudget (b c : ℕ) : ℕ :=
  (genericallyFinite_positiveModels base ι b c).choose

variable (A : Phase k p n) (size : A.bounded b) (odd : ringChar k ≠ 2)
variable {S C : Set (Vec (Alg k) p)} (top : topComponent S C e)
    (finite : BoundedFiniteComponent A C c)
local notation "I" => vanishingIdeal (Alg k) C

include size odd top finite in
theorem finitePositiveEquation_exists :
    ∃ D : Poly (Alg k) p, D ∉ (I) ∧ D.totalDegree ≤ finitePositiveModelBudget base ι b c ∧
      complexity (points (I) D) (finitePositiveModelBudget base ι b c) ∧
      dimAtMost (C \ points (I) D) ((e:ℤ)-1) ∧
      ∀ (ψ : AddChar k ℂ) (j : ℕ), (E).lisse A ψ (j+1) (points (I) D) →
        Nonempty (LisseStalkModel (E) A ψ (j+1) (points (I) D)) := by
  have closed : zeroLocus (Alg k) (I) = C := top.1
  let : (I).IsPrime := top.2.1
  have src := (genericallyFinite_positiveModels base ι b c).choose_spec k p n A size odd (I)
    (by rw [closed]; exact finite.bounded) (fun H nz ↦ by simpa only [closed] using finite.dense H nz) e
    (by rw [closed]; exact top.2.2.1)
  simpa only [closed,finitePositiveModelBudget] using src

/-- The same principal open for every character and every positive degree.
Its equation is selected from the proved finite-fibre theorem. -/
def finitePositiveModelOpen : Set (Vec (Alg k) p) :=
  points (I) (finitePositiveEquation_exists base ι A size odd top finite).choose

theorem finitePositiveModelOpen_spec :
    complexity (finitePositiveModelOpen base ι A size odd top finite) (finitePositiveModelBudget base ι b c) ∧
    dimAtMost (C \ finitePositiveModelOpen base ι A size odd top finite) ((e:ℤ)-1) ∧
    ∀ (ψ : AddChar k ℂ) (j : ℕ), (E).lisse A ψ (j+1) (finitePositiveModelOpen base ι A size odd top finite) →
      Nonempty (LisseStalkModel (E) A ψ (j+1) (finitePositiveModelOpen base ι A size odd top finite)) :=
  (finitePositiveEquation_exists base ι A size odd top finite).choose_spec.2.2

/-- A degree and component for which the geometric construction and
the original lissity predicate on its chosen chart supply the model. -/
def coveredFinitePositive (ψ : AddChar k ℂ) (i c : ℕ) : Prop :=
  ∃ j : ℕ, i = j+1 ∧ ∃ h : BoundedFiniteComponent A C c,
    (E).lisse A ψ i (finitePositiveModelOpen base ι A size odd top h)

/-- The integral-format test retains every parameter where the finite positive-degree result
cannot be applied, including the independent seed lissity test. For the remaining opens, existence
of a lisse structure is a hypothesis on the same realization. -/
def RemainingIntegralFormatGenericLisseModels : Prop :=
  ∀ b c (p n : Fin (b+1)) (s : IntegralPhaseFormats b),
    ∃ u, ∀ (k : Type) [Field k] [Fintype k]
      (θ : MvPolynomial (PhaseParameterVariables p.val n.val b s) ℤ →+* Alg k)
      (A : Phase k p.val n.val) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (size : A.bounded b),
      IntegralPatternPresentsPhase A s θ → ψ ≠ 1 → ∀ i e (S C : Set (Vec (Alg k) p.val)),
      complexity S c → affineDim S = ↑(e : ℕ) → ∀ top : topComponent S C e,
      ¬ coveredFinitePositive base ι A size odd top ψ i c →
      ∃ U, complexity U u ∧ Nonempty (LisseStalkModel (E) A ψ i U) ∧ dimAtMost (C \ U) ((e : ℤ)-1)

/-- Exact reduction with the original quantifiers on support sets and
their components. No requirement on the seed is added to the original
integral-format input. -/
theorem integralFormatGenericLisseModels_iff_remaining :
    IntegralFormatGenericLisseModels (E) ↔ RemainingIntegralFormatGenericLisseModels base ι := by
  constructor
  · intro full b c p n s
    obtain ⟨u,allCases⟩ := full b c p n s
    exact ⟨u,fun k _ _ θ A ψ odd size pres nt i e S C cx dim top _ ↦
      allCases k θ A ψ odd size pres nt i e S C cx dim top⟩
  · intro remaining b c p n s
    obtain ⟨u,residual⟩ := remaining b c p n s
    refine ⟨max u (finitePositiveModelBudget base ι b c),fun k _ _ θ A ψ odd size pres nt i e S C cx dim top ↦ ?_⟩
    by_cases known : coveredFinitePositive base ι A size odd top ψ i c
    · obtain ⟨j,rfl,finite,seed⟩ := known
      obtain ⟨cap,drop,model⟩ := finitePositiveModelOpen_spec base ι A size odd top finite
      exact ⟨_,cap.enlarge (le_max_right ..),model ψ j seed,drop⟩
    · obtain ⟨U,cap,model,drop⟩ := residual k θ A ψ odd size pres nt i e S C cx dim top known
      exact ⟨U,cap.enlarge (le_max_left ..),model,drop⟩

theorem genericLisseModels_iff_remainingIntegralFormats :
    GenericLisseModels (E) ↔ RemainingIntegralFormatGenericLisseModels base ι :=
  (genericLisseModels_iff_integralFormats _).trans (integralFormatGenericLisseModels_iff_remaining base ι)

end DimensionGrowth.Fourier
