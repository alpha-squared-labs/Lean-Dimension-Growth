/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneUnramifiedChart
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTraceBounds
public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseBounds
import TauCeti.Algebra.MvPolynomial.PDeriv
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists

/-! For the trace-and-weight bound it suffices to prove cohomological vanishing on regular plane
charts with the original finite-field phase and additive character. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

def regularPlanePhase {k : Type} [Field k] (P : Poly k 2) : Phase k 0 2 :=
  polynomialPhase (planeCurveRegularChart (geometric P)) (X (Fin.last 1))

theorem regularPlanePhase_definedOver {k : Type} [Field k] (P : Poly k 2) : (regularPlanePhase P).definedOver := by
  apply polynomialPhase_definedOver
  intro σ x
  change (eval _ (geometric P)=0 ∧ eval _ (pderiv 0 (geometric P))≠0) ↔
    (eval x (geometric P)=0 ∧ eval x (pderiv 0 (geometric P))≠0)
  rw [show pderiv 0 (geometric P)=geometric (pderiv 0 P) from pderiv_map,eval_geometric_conjugate,
    eval_geometric_conjugate,map_eq_zero_iff _ σ.injective,map_ne_zero_iff _ σ.injective]

theorem regularPlanePhase_bounded (d : ℕ) : ∃ b,∀ (k : Type) [Field k] (P : Poly k 2),P.totalDegree≤d →
    (regularPlanePhase P).bounded b := by
  obtain ⟨b,phase⟩ := geometricPolynomialPhase_bounded 2 (2+(d+2)+1) 1
  refine ⟨b,?_⟩
  intro k _ P deg
  let G := geometric P
  have dg : G.totalDegree≤d := by simpa only [G,geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using deg
  let Z : Chart (Alg k) 2 := ⟨[G],[pderiv 0 G]⟩
  have bounded : Z.bounded (d+2) := by
    have dq := totalDegree_pderiv_le 0 G
    simp [Z,Chart.bounded]
    omega
  apply phase
  · have eq : planeCurveRegularChart G=Z.carrier := by
      ext x
      simp [Z,Chart.carrier,planeCurveRegularChart,affinePlaneZeros]
    rw [show planeCurveRegularChart (geometric P)=Z.carrier from eq]
    exact Chart.complexity_carrier bounded
  · simp [geometric]

theorem planeCoordinatePhase_trace {k : Type} [Field k] [Fintype k] (S : Set (Vec (Alg k) 2)) (ψ : AddChar k ℂ) :
    extensionSum (polynomialPhase S (X (Fin.last 1) : Poly k 2)) (Algebra.ofId k (Alg k)) ψ 0=
      topTwistMaskedSum S (X (Fin.last 1)) ψ := by
  let ι := Algebra.ofId k (Alg k)
  have inv (a : k) : geometricValue ι (ι a)=a := Function.leftInverse_invFun ι.injective a
  have unit : geometricValue ι 1=1 := by simpa only [map_one] using inv 1
  unfold extensionSum topTwistMaskedSum phaseSum
  apply Finset.sum_congr rfl
  intro x _
  change (if extendVec ι.toRingHom x∈S then
    (quadraticChar k (geometricValue ι 1):ℂ)*extendChar (E:=k) ψ
      (geometricValue ι (eval (extendVec ι.toRingHom x) (geometric (X (Fin.last 1) : Poly k 2)))) else 0)=_
  simp only [unit,map_one,Int.cast_one,one_mul,geometric,map_X,eval_X,extendVec,extendChar,Algebra.trace_self_apply,
    geomGrid,Set.mem_ofPred_eq]
  by_cases hx : extendVec ι.toRingHom x∈S
  · exact (ite_eq_left hx).trans ((congrArg ψ (inv _)).trans (ite_eq_left hx).symm)
  exact (ite_eq_right hx).trans (ite_eq_right hx).symm

theorem regularPlanePhase_trace {k : Type} [Field k] [Fintype k] (P : Poly k 2) (ψ : AddChar k ℂ) :
    extensionSum (regularPlanePhase P) (Algebra.ofId k (Alg k)) ψ 0=
      topTwistMaskedSum (planeCurveRegularChart (geometric P)) (X (Fin.last 1)) ψ :=
  planeCoordinatePhase_trace _ ψ

/-- On any bounded ground-field chart, vanishing in degrees two through
four on the given realization implies the square-root estimate. -/
theorem planeCoordinate_bound_of_ranks (H : EtaleData) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H) (b : ℕ) : ∃ (C : ℝ) (p : ℕ), 0 < C ∧
    ∀ (k : Type) [Field k] [Fintype k], p < ringChar k → ∀ S : Set (Vec (Alg k) 2),
      let P := polynomialPhase S (X (Fin.last 1) : Poly k 2)
      P.definedOver → P.bounded b →
      (∀ ψ : AddChar k ℂ, ψ ≠ 1 → ∀ i, 2 ≤ i → i ≤ 4 → H.rank P ψ 0 i = 0) → planePhaseBound S C := by
  obtain ⟨C,p,estimate⟩ := extensionSum_of_geometricRank H trace betti b
  refine ⟨(C:ℝ)+1,max 2 p,by positivity,?_⟩
  intro k _ _ large S P defined bounded van ψ nt
  let ι := Algebra.ofId k (Alg k)
  have odd := ne_of_gt ((le_max_left ..).trans_lt large)
  have bounds := estimate k 0 2 P ψ ((le_max_right ..).trans_lt large) odd defined bounded nt k ι 0
  have cap := (trace k 0 2 P ψ odd defined ⟨_,bounded⟩ nt k ι 0).1
  have saved := bounds.1 1 (fun i hi ↦ by
    by_cases le : i≤4
    · rw [show extendVec ι.toRingHom (0 : Vec k 0) = 0 from Subsingleton.elim ..]
      exact van ψ nt i (by omega) le
    exact (cap i).2.2.2 (by omega))
  rw [show extensionSum P ι ψ 0 = _ from planeCoordinatePhase_trace S ψ, Nat.cast_one,←Real.sqrt_eq_rpow] at saved
  exact saved.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

/-- Only the degrees two through four of a two-variable phase with no
parameters are needed. The smooth open uses the actual second coordinate. -/
def RegularPlaneRankVanishing (H : EtaleData) : Prop :=
  ∀ d : ℕ,∃ p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
    ∀ (P : Poly k 2),Irreducible (geometric P) → P.totalDegree≤d →
      planePhaseFinite (affinePlaneZeros (geometric P)) → ∀ ψ : AddChar k ℂ,ψ≠1 →
      ∀ i : ℕ, 2 ≤ i → i ≤ 4 → H.rank (regularPlanePhase P) ψ 0 i=0

theorem topDegreeTwists_of_regularPlaneRanks (H : EtaleData) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H) (vanish : RegularPlaneRankVanishing H) : Claim.topDegreeTwists := by
  apply topDegreeTwists_of_regularPlaneEquation
  intro d
  obtain ⟨b,bounded⟩ := regularPlanePhase_bounded d
  obtain ⟨C,p,cp,estimate⟩ := planeCoordinate_bound_of_ranks H trace betti b
  obtain ⟨q,van⟩ := vanish d
  refine ⟨C,max p q,cp,?_⟩
  intro k _ _ large P irr deg finite
  exact estimate k ((le_max_left ..).trans_lt large) _ (regularPlanePhase_definedOver P)
    (bounded k P deg) (van k ((le_max_right ..).trans_lt large) P irr deg finite)

end DimensionGrowth
