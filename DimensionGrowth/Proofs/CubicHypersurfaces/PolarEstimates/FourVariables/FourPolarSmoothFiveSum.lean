/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSmoothFiveRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSliceCompletion
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.PoissonBudget

/-! The original product-weight sum on a good five-dimensional slice of the polar pencil estimates
in singular codimension four. The dyadic budget is applied at the very same large prime and is
uniform in the outer offset and an arbitrary linear additive twist. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical SchwartzMap
namespace DimensionGrowth

theorem fourPolar_smoothFive_originalSum (sections : Claim.allGeometricSections)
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
          dimAtMost (singularCI ![atInfinity q,atInfinity f]) 0 →
          Q.IsHomogeneous 2 → F.IsHomogeneous 3 → dimAtMost (singularCI ![geometric Q,geometric F]) 0 →
          (∀ x, (eval (Fin.snoc x 1) Q=0 ∧ eval (Fin.snoc x 1) F=0) ↔ (eval x q=0 ∧ eval x f=0)) →
          ∀ h : Vec (𝓞 K) 5, (∀ i,h i∈I ∧ integralWidth (h i:K) (A*B)) →
          ∀ l : Vec (𝓞 K ⧸ J) 5, let red := Ideal.Quotient.mk J
          ‖∑' x,shiftProduct b w t ht h x*((centered (f+q) Set.univ (red ∘ x) *
              centered f Set.univ (red ∘ x))*ψ (dot l (red ∘ x)))‖ ≤ U*B^(9/5:ℝ) := by
  obtain ⟨c,_,p,localRows⟩ := fourPolar_smoothFive_endpointRows sections marmon weil
  let M := max A c
  have mo : 1≤M := ao.trans (le_max_left ..)
  let table := fourPolarSmoothFiveTable
  obtain ⟨d,modulate⟩ := polarRows_modulate 5 11
  obtain ⟨u,up,complete⟩ := fixedShiftPoisson_of_rows budget K 5 d table b w M mo
  let W := ∑ a ∈ table.toFinset,max 1 ((2:ℝ)^a.1)
  have wp : 0≤W := Finset.sum_nonneg fun a _ ↦ zero_le_one.trans (le_max_left ..)
  let T := (2:ℝ)^(finrank ℚ K)*M
  refine ⟨u*W,mul_nonneg up wp,p,max 2 (T+1),?_⟩
  intro B high t ht vol I J small big distinct
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ char prime q f Q F ψ nontriv qdeg fdeg top dim infinity quad cubic proj eq h loc l red
  have two : 2≤B := (le_max_left ..).trans high
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  obtain ⟨primes,scale,_,low,upper,apart⟩ := twoPrime_dyadic_scales (M:=M) (θ:=1/5) bp
    (by norm_num;exact small) (by norm_num;exact big) distinct
    ((lt_add_one T).trans_le ((le_max_right ..).trans high))
  let g (x : Vec (𝓞 K ⧸ J) 5) := centered (f+q) Set.univ x*centered f Set.univ x
  obtain ⟨S,classes,cover⟩ := localRows _ char prime q f Q F ψ nontriv qdeg fdeg top dim infinity quad cubic proj eq
  have data : rows (singleFT ψ g) table 11 M := by
    refine ⟨S,classes,?_⟩
    intro x
    obtain ⟨a,inTable,inside,cap⟩ := cover x
    exact ⟨a,inTable,inside,cap.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩
  have shift (i) : h i∈I ∧ integralWidth (h i:K) (M*B) :=
    ⟨(loc i).1,(loc i).2.1,fun v ↦ ((loc i).2.2 v).trans (mul_le_mul_of_nonneg_right (le_max_left ..) bp.le)⟩
  have bound := complete B t ht two vol I J big.1 small.1 primes scale low upper apart ψ nontriv h shift _
    (modulate _ ψ g table M data l)
  have price : (∑ a ∈ table.toFinset,(J.absNorm:ℝ)^a.1*(B^(1/5:ℝ))^(-(a.2:ℤ)))≤W*B^(9/5:ℝ) := by
    dsimp only [W]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have exp : (1+(1/5:ℝ))*a.1-(1/5:ℝ)*a.2≤(5:ℝ)-3-1/5 := by
      have mem := List.mem_toFinset.mp ha
      simp only [table,fourPolarSmoothFiveTable,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> norm_num
    convert dyadicPrime_budget_exponent (n:=5) bo low upper exp using 1; norm_num
  exact (bound.trans (mul_le_mul_of_nonneg_left price up)).trans_eq (mul_assoc ..).symm

end DimensionGrowth
