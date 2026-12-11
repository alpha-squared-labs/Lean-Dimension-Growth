/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneParameterSum
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistRegularPlaneTrace
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! On the dense finite étale parameter chart it suffices to compare
degrees two through four of the original trace realization. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical Polynomial
namespace DimensionGrowth.PlanePhaseCover

def phase {k : Type} [Field k] (P : Poly k 2) : Phase k 0 2 :=
  polynomialPhase (locus (geometric P)) (X (Fin.last 1))

theorem phase_definedOver {k : Type} [Field k] (P : Poly k 2) : (phase P).definedOver := by
  apply polynomialPhase_definedOver
  intro σ x
  let G := geometric P
  let D := denominator (iterated (Alg k) G)
  have fixed : map σ.toRingHom G = G := by
    change map σ.toRingHom (map (algebraMap k (Alg k)) P) = _
    rw [map_map, show σ.toRingHom.comp (algebraMap k (Alg k)) = algebraMap k (Alg k) from RingHom.ext σ.commutes]
    rfl
  have invariant : D.map σ.toRingHom = D := by
    dsimp only [D]
    rw [←denominator_map,fixed]
  change (eval _ (geometric P)=0 ∧ eval _ (mask G)≠0) ↔ (eval x (geometric P)=0 ∧ eval x (mask G)≠0)
  rw [eval_geometric_conjugate, mask_eval, mask_eval, map_eq_zero_iff _ σ.injective]
  change (_ ∧ D.eval (σ (x 1)) ≠ 0) ↔ (_ ∧ D.eval (x 1) ≠ 0)
  rw [show D.eval (σ (x 1)) = σ (D.eval (x 1)) from
    (congrArg (Polynomial.eval (σ (x 1))) invariant.symm).trans (Polynomial.eval_map_apply (p := D) σ.toRingHom (x 1)),
    map_ne_zero_iff _ σ.injective]

theorem phase_bounded (d : ℕ) : ∃ b,∀ (k : Type) [Field k] (P : Poly k 2),
    P.totalDegree ≤ d → (phase P).bounded b := by
  let h := (2*d+1)*d
  obtain ⟨b,bound⟩ := geometricPolynomialPhase_bounded 2 (2+(h+2)+1) 1
  refine ⟨b,?_⟩
  intro k _ P deg
  let G := geometric P
  have dg : G.totalDegree ≤ d := by simpa only [G,geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using deg
  let Z : Chart (Alg k) 2 := ⟨[G],[mask G]⟩
  have md : (mask G).totalDegree ≤ h := (mask_degree G).trans (Nat.mul_le_mul (by omega) dg)
  have dh : d ≤ h := by dsimp [h]; nlinarith
  have good : Z.bounded (h+2) := by simp [Z,Chart.bounded]; omega
  apply bound
  · have eq : locus G = Z.carrier := by ext x; simp [locus,Z,Chart.carrier,affinePlaneZeros]
    rw [show locus (geometric P)=Z.carrier from eq]
    exact Chart.complexity_carrier good
  · simp [geometric]

def ParameterRanks (H : EtaleData) : Prop :=
  ∀ d : ℕ, ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ P : Poly k 2, Irreducible (geometric P) → P.totalDegree ≤ d →
      planePhaseFinite (affinePlaneZeros (geometric P)) → ∀ ψ : AddChar k ℂ, ψ ≠ 1 →
        ∀ i : ℕ, 2 ≤ i → i ≤ 4 → H.rank (phase P) ψ 0 i = 0

theorem topDegreeTwists_of_parameterRanks (H : EtaleData) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H) (vanish : ParameterRanks H) : Claim.topDegreeTwists := by
  apply topDegreeTwists_of_parameterEstimate
  intro d
  obtain ⟨b, bounded⟩ := phase_bounded d
  obtain ⟨C,p,cp,estimate⟩ := planeCoordinate_bound_of_ranks H trace betti b
  obtain ⟨q, van⟩ := vanish d
  refine ⟨C,max p q,cp,?_⟩
  intro k _ _ large P irr deg finite
  exact estimate k ((le_max_left ..).trans_lt large) _ (phase_definedOver P)
    (bounded k P deg) (van k ((le_max_right ..).trans_lt large) P irr deg finite)

end DimensionGrowth.PlanePhaseCover
