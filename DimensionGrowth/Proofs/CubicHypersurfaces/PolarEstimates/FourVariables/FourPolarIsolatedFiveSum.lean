/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarIsolatedFiveRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarDyadicSums

/-! Poisson summation on a good isolated five-variable slice in the polar pencil estimates in
singular codimension four. The two exceptional levels each cost exactly `B²` after dual-lattice
weighting. All constants are uniform in the residue polynomials, displacement and twist. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical SchwartzMap
namespace DimensionGrowth

private theorem isolated5_exponents (a : ℝ × ℕ) (mem : a∈fourPolarIsolatedFiveTable) :
    0≤a.1 ∧ (6/5:ℝ)*a.1-a.2/5≤(2:ℝ) := by
  simp only [fourPolarIsolatedFiveTable,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> norm_num

theorem fourPolar_isolatedFive_dyadicBudget {B Q : ℝ} (bo : 1≤B) (qp : 0≤Q) (upper : Q≤2*B^(6/5:ℝ)) :
    (∑ a ∈ fourPolarIsolatedFiveTable.toFinset,Q^a.1*(B^(1/5:ℝ))^(-(a.2:ℤ))) ≤
      (∑ a ∈ fourPolarIsolatedFiveTable.toFinset,(2:ℝ)^a.1)*B^(2:ℝ) :=
  fourPolar_dyadicRowBudget bo qp upper fourPolarIsolatedFiveTable _ isolated5_exponents

/-- The original integral-basis product weight, with an arbitrary residue
linear twist, on a single good offset. Both primes are the ones specified
by the differencing argument for the original number-field box. -/
theorem fourPolar_isolatedFive_originalSum (sections : Claim.allGeometricSections)
    (marmon : Claim.affineCompleteIntersection) (weil : Claim.smoothLeadingFormSum)
    (budget : Claim.arithmeticDisplacementBudget) (K : Type) [Field K] [NumberField K]
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (w : 𝓢(ℝ,ℂ)) (A : ℝ) (ao : 1≤A) :
    ∃ U ≥ (0:ℝ), ∃ p₀ : ℕ, ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (t : ℝ) (ht : 0<t), t^(finrank ℚ K)=B →
      ∀ (I J : Ideal (𝓞 K)) (_small : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))),
        I≠J →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        ∀ [Fintype (𝓞 K ⧸ J)], p₀<ringChar (𝓞 K ⧸ J) → Fintype.card (𝓞 K ⧸ J)=ringChar (𝓞 K ⧸ J) →
        ∀ (q f : Poly (𝓞 K ⧸ J) 5) (Q F : Poly (𝓞 K ⧸ J) 6) (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 →
          q.totalDegree=2 → f.totalDegree=3 → smoothTop f →
          affineDim {x | eval x (atInfinity q)=0 ∧ eval x (atInfinity f)=0}=3 →
          dimAtMost (singularCI ![atInfinity q,atInfinity f]) 1 →
          Q.IsHomogeneous 2 → F.IsHomogeneous 3 → dimAtMost (singularCI ![geometric Q,geometric F]) 1 →
          fourPolarCommonCritical (geometric Q) (geometric F)⊆{0} →
          (∀ x, (eval (Fin.snoc x 1) Q=0 ∧ eval (Fin.snoc x 1) F=0) ↔ (eval x q=0 ∧ eval x f=0)) →
          ∀ h : Vec (𝓞 K) 5, (∀ i,h i∈I ∧ integralWidth (h i:K) (A*B)) →
          ∀ l : Vec (𝓞 K ⧸ J) 5, let red := Ideal.Quotient.mk J
          ‖∑' x,shiftProduct b w t ht h x*((centered (f+q) Set.univ (red ∘ x) *
              centered f Set.univ (red ∘ x))*ψ (dot l (red ∘ x)))‖ ≤ U*B^(2:ℝ) := by
  obtain ⟨d,p,c,_,localRows⟩ := fourPolar_isolatedFive_endpointRows sections marmon weil
  obtain ⟨U,up,B₀,complete⟩ := fourPolar_twistedSum_of_dyadicRows budget K 5 d fourPolarIsolatedFiveTable _
    isolated5_exponents b w A c ao
  refine ⟨U,up,p,B₀,?_⟩
  intro B high t ht vol I J small big distinct
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ char prime q f Q F ψ nontriv qdeg fdeg top dim infinity quad cubic proj critical eq
  exact complete B high t ht vol I J small big distinct ψ nontriv _ (localRows _ char prime q f Q F ψ nontriv
    qdeg fdeg top dim infinity quad cubic proj critical eq)

end DimensionGrowth
