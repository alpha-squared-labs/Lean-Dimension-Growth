/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericallyFinitePhaseModels
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteTableLisse

/-! Remove finite free character charts from the remaining integral
format tests using their explicit discriminant. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped TensorProduct Classical
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier FiniteParameterChart
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 800000

variable {k : Type} [Field k] [Fintype k] {p n b t m : ℕ}

/-- A presentation of the original domain, additive phase, and Kummer
unit on a finite free chart. The equation indexing this predicate is the
trace discriminant computed from the table. -/
inductive FiniteTablePresents (A : Phase k p n) (I : Ideal (Poly (Alg k) p)) (t : ℕ) :
    Poly (Alg k) p → Prop where
  | ofBasis {d : ℕ} (rankBound : d ≤ t)
      (B : Type) [CommRing B] [Algebra (Poly (Alg k) p ⧸ I) B]
      (e : Module.Basis (Fin d) (Poly (Alg k) p ⧸ I) B)
      (c : Fin d → Fin d → Fin d → Poly (Alg k) p)
      (table : ∀ i j l, Ideal.Quotient.mk I (c i j l) = e.repr (e i * e j) l)
      (degree : ∀ i j l, (c i j l).totalDegree ≤ t)
      (generic : Algebra.Etale (FractionRing (Poly (Alg k) p ⧸ I))
        (FractionRing (Poly (Alg k) p ⧸ I) ⊗[Poly (Alg k) p ⧸ I] B))
      (V : Type) [CommRing V] [Nontrivial V] [Algebra k V]
      [Algebra (Localization.Away (Ideal.Quotient.mk I (FiniteTable.equation c))) V]
      (pres : V ≃ₐ[Localization.Away (Ideal.Quotient.mk I (FiniteTable.equation c))]
        Localization.Away (Ideal.Quotient.mk I (FiniteTable.equation c)) ⊗[Poly (Alg k) p ⧸ I] B)
      (r u : V) (unit : IsUnit u)
      (chart : ∀ z : points I (FiniteTable.equation c),
        ∃ v : algebraPoints I (FiniteTable.equation c) V z ≃ A.domain z.val,
          ∀ x, read I (FiniteTable.equation c) V z x r = A.value z.val (v x).val ∧
            read I (FiniteTable.equation c) V z x u = A.unit z.val (v x).val ∧
            ∀ a : k, read I (FiniteTable.equation c) V z x (algebraMap k V a) = algebraMap k (Alg k) a) :
      FiniteTablePresents A I t (FiniteTable.equation c)

/-- Uniform open complexity for parameter arity at most b and table rank,
table degrees, and component complexity at most t. -/
def finiteTableOpenBudget (b t : ℕ) : ℕ :=
  let h := b + (t*(t+t)+1) + 1
  t + h + t*h

variable (base : EtaleData) (ι : Coeff →+* ℂ)
local notation "E" => base.withGeometricRanks ι

/-- All additive characters and cohomological degrees use the same
bounded discriminant open. The independent seed lissity predicate is
needed precisely to supply the corresponding field of the stalk model. -/
theorem FiniteTablePresents.genericModels {A : Phase k p n} {I : Ideal (Poly (Alg k) p)} [I.IsPrime]
    {D : Poly (Alg k) p} (realization : FiniteTablePresents A I t D)
    (cc : complexity (zeroLocus (Alg k) I) t) (dim : affineDim (zeroLocus (Alg k) I) = m)
    (size : A.bounded b) (odd : ringChar k ≠ 2) :
    complexity (points I D) (finiteTableOpenBudget b t) ∧
    dimAtMost (zeroLocus (Alg k) I \ points I D) ((m:ℤ)-1) ∧
    ∀ (ψ : AddChar k ℂ) (i : ℕ), (E).lisse A ψ i (points I D) →
      Nonempty (LisseStalkModel (E) A ψ i (points I D)) := by
  cases realization with
  | @ofBasis d rankBound B _ _ e c table degree generic V _ _ _ _ pres r u unit chart =>
    obtain ⟨_,_,cx,drop,models⟩ := FiniteTable.signedModels I B e c table V pres degree generic cc dim
      A size odd r u unit chart base ι
    have deg := Nat.mul_le_mul_right (t+t) rankBound
    have arity := size.1.1
    have cap : p+(d*(t+t)+1)+1 ≤ b+(t*(t+t)+1)+1 := by omega
    exact ⟨cx.enlarge (Nat.add_le_add (Nat.add_le_add_left cap t) (Nat.mul_le_mul_left t cap)),
      drop,fun ψ i ↦ (models ψ i).2⟩

/-- The covered cases record the independently bounded component, the
actual table chart, and the original seed comparison on that chart. -/
def coveredFiniteTable (A : Phase k p n) (C : Set (Vec (Alg k) p)) (ψ : AddChar k ℂ) (i t : ℕ) : Prop :=
  complexity C t ∧ ∃ D : Poly (Alg k) p, FiniteTablePresents A (vanishingIdeal (Alg k) C) t D ∧
    (E).lisse A ψ i (points (vanishingIdeal (Alg k) C) D)

/-- Quantification is unchanged on every integral format. A table budget
is fixed before the characteristic, field, coefficients, character, and
degree are chosen. -/
def RemainingIntegralTableGenericLisseModels (budget : ℕ → ℕ → ℕ := fun b c ↦ b+c+1) : Prop :=
  ∀ b c (p n : Fin (b+1)) (s : IntegralPhaseFormats b),
    ∃ u, ∀ (k : Type) [Field k] [Fintype k]
      (θ : MvPolynomial (PhaseParameterVariables p.val n.val b s) ℤ →+* Alg k)
      (A : Phase k p.val n.val) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (size : A.bounded b),
      IntegralPatternPresentsPhase A s θ → ψ ≠ 1 → ∀ i e (S C : Set (Vec (Alg k) p.val)),
      complexity S c → affineDim S = ↑(e : ℕ) → ∀ top : topComponent S C e,
      ¬ coveredFinitePositive base ι A size odd top ψ i c →
      ¬ coveredFiniteTable base ι A C ψ i (budget b c) →
      ∃ U, complexity U u ∧ Nonempty (LisseStalkModel (E) A ψ i U) ∧ dimAtMost (C \ U) ((e:ℤ)-1)

/-- A bounded finite free table discharges a test by its geometric model;
the previously established positive-degree exclusions are retained. -/
theorem remainingIntegralFormats_iff_remainingTables (budget : ℕ → ℕ → ℕ := fun b c ↦ b+c+1) :
    RemainingIntegralFormatGenericLisseModels base ι ↔ RemainingIntegralTableGenericLisseModels base ι budget := by
  constructor
  · intro all b c p n s
    obtain ⟨u,tests⟩ := all b c p n s
    exact ⟨u,fun k _ _ θ A ψ odd size pres nt i e S C cx dim top noFinite _ ↦
      tests k θ A ψ odd size pres nt i e S C cx dim top noFinite⟩
  · intro remaining b c p n s
    obtain ⟨u,tests⟩ := remaining b c p n s
    refine ⟨max u (finiteTableOpenBudget b (budget b c)),fun k _ _ θ A ψ odd size pres nt i e S C cx dim top noFinite ↦ ?_⟩
    by_cases h : coveredFiniteTable base ι A C ψ i (budget b c)
    · obtain ⟨cc,D,table,seed⟩ := h
      let I := vanishingIdeal (Alg k) C
      have closed : zeroLocus (Alg k) I = C := top.1
      let : I.IsPrime := top.2.1
      have ⟨bounded,drop,model⟩ := table.genericModels base ι (I:=I) (closed ▸ cc) (closed ▸ top.2.2.1) size odd
      exact ⟨_,bounded.enlarge (le_max_right ..),model ψ i seed,by simpa only [closed] using drop⟩
    · obtain ⟨U,bounded,model,drop⟩ := tests k θ A ψ odd size pres nt i e S C cx dim top noFinite h
      exact ⟨U,bounded.enlarge (le_max_left ..),model,drop⟩

/-- Exact reduction of the original generic lisse model statement. -/
theorem genericLisseModels_iff_remainingIntegralTableFormats (budget : ℕ → ℕ → ℕ := fun b c ↦ b+c+1) :
    GenericLisseModels (E) ↔ RemainingIntegralTableGenericLisseModels base ι budget :=
  (genericLisseModels_iff_remainingIntegralFormats base ι).trans
    (remainingIntegralFormats_iff_remainingTables base ι budget)

end DimensionGrowth.Fourier
