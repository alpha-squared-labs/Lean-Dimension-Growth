/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarAffineCurveDimension
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarBoundedGraph
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveSums
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSliceFrequencies

/-! Good and exceptional ternary offsets at the original pair of prime
ideals. On a bad offset the whole Fourier transform costs O(Q), including
the two single cubic indicators after centering. -/

public noncomputable section
open MvPolynomial NumberField Module
open scoped Classical SchwartzMap
namespace DimensionGrowth

@[expose] def fourPolarLineFreeTest : FourPolarGraphTest 3 :=
  fun k _ _ S ↦ ∀ x v : Vec (Alg k) 3,v≠0 → ¬∀ t : Alg k,x+t • v∈S

theorem fourPolar_badCurveRows (weil : Claim.smoothLeadingFormSum) :
    ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k], 3<ringChar k →
    ∀ (q f : Poly k 3) (ψ : AddChar k ℂ), ψ≠1 → q.totalDegree=2 → f.totalDegree=3 → smoothTop f →
    affineDim {x | eval x (atInfinity q)=0 ∧ eval x (atInfinity f)=0}=1 →
    rows (singleFT ψ (fun x ↦ centered (f+q) Set.univ x*centered f Set.univ x)) [(1,0)] 7 C := by
  obtain ⟨C,bound⟩ := finiteFieldConstructible_count 7 3
  refine ⟨C+17,?_⟩
  intro k _ _ large q f ψ nontriv dq df sf dim
  let X := {x | eval x (geometric q)=0 ∧ eval x (geometric f)=0}
  let V := {x : Vec k 3 | eval x q=0 ∧ eval x f=0}
  let R := residueSize k
  have rp : 0<R := Nat.cast_pos.mpr Fintype.card_pos
  have ro : 1≤R := Nat.one_le_cast.mpr Fintype.card_pos
  have prime : Nat.Coprime 3 (ringChar k) :=
    ((CharP.char_is_prime k (ringChar k)).coprime_iff_not_dvd.mpr fun divides ↦
      large.not_ge (Nat.le_of_dvd (by decide) divides)).symm
  let chart : Chart (Alg k) 3 := ⟨[geometric q,geometric f],[]⟩
  have gd (g : Poly k 3) : (geometric g).totalDegree=g.totalDegree := by
    simp only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective]
  have small : chart.bounded 3 := by
    refine ⟨by simp [chart],?_⟩
    intro P hp
    rcases (show P=geometric q ∨ P=geometric f by simpa [chart] using hp) with rfl|rfl
    · rw [gd,dq];decide
    · rw [gd,df]
  have eq : X=chart.carrier := by ext x;simp [X,chart,Chart.carrier]
  have cx : complexity X 7 := eq ▸ Chart.complexity_carrier small
  have actual := fourPolar_affineCurve_dimension q f dq df dim
  have count := (bound k X 1 cx (dimAtMost_of_affineDim_le X actual.le)).2
  have grid : {x | geomGrid X x}=V := by
    ext x
    change (eval (extendVec (algebraMap k (Alg k)) x) (geometric q)=0 ∧
      eval (extendVec (algebraMap k (Alg k)) x) (geometric f)=0) ↔ _
    have value (g : Poly k 3) : eval (extendVec (algebraMap k (Alg k)) x) (geometric g)=
        algebraMap k (Alg k) (eval x g) := (MvPolynomial.map_eval _ x g).symm
    simp [value,V]
  rw [grid,pow_one] at count
  let O : Chart (Alg k) 3 := ⟨[],[]⟩
  have all : complexity (Set.univ : Set (Vec (Alg k) 3)) 7 := by
    have h : O.bounded 3 := by simp [O,Chart.bounded]
    simpa [O,Chart.carrier] using Chart.complexity_carrier h
  refine ⟨fun _ ↦ Set.univ,?_,?_⟩
  · intro a mem
    obtain rfl : a=(1,0) := List.mem_singleton.mp mem
    exact ⟨all,Or.inr ⟨by decide,by simp [affineDim_univ]⟩⟩
  intro v
  refine ⟨(1,0),List.mem_singleton.mpr rfl,Set.mem_univ _,?_⟩
  have marginal := curve_marginals weil q f ψ nontriv dq df sf prime v
  rw [polarCenteredIndicator_FT (by decide : 2≤3) ψ nontriv q f v] at marginal
  have additive : ‖phaseSum ψ V (dot v)‖≤C*R := (endpointPhaseSum_le_card ψ V _).trans count
  have zero : ‖(if v=0 then (Fintype.card k:ℂ)^(3-2:ℕ) else 0)‖≤R := by
    by_cases nv : v=0 <;> simp [nv,R,residueSize]
  have total := (norm_sub_le ..).trans (add_le_add additive zero)
  have half : R^(1/2:ℝ)≤R := (Real.rpow_le_rpow_of_exponent_le ro (by norm_num : (1/2:ℝ)≤1)).trans_eq (Real.rpow_one R)
  change _≤(C+17)*R^(1:ℝ)
  rw [Real.rpow_one]
  exact (marginal.trans (add_le_add total (mul_le_mul_of_nonneg_left half (by norm_num : (0:ℝ)≤16)))).trans_eq (by ring)

/-- The original weighted ternary sum costs B^(4/5) on a line-free offset
and B^(6/5) for every offset, with the same primes and arbitrary twist. -/
theorem fourPolar_curveOffsetEstimates (top : Claim.topDegreeTwists) (weil : Claim.smoothLeadingFormSum)
    (budget : Claim.arithmeticDisplacementBudget) (K : Type) [Field K] [NumberField K]
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) :
    FourPolarOffsetEstimatesFor K 3 false fourPolarLineFreeTest (4/5) (6/5) b := by
  intro _ w _ _ _ _ M mo
  obtain ⟨d,t,certificate⟩ := fourPolar_curveCertificate_of_noLine
  obtain ⟨g,gp,p,B₁,good⟩ := fourPolar_curve_originalSum top weil budget K 7 d t b w M mo
  obtain ⟨c,profile⟩ := fourPolar_badCurveRows weil
  obtain ⟨e,ep,B₂,bad⟩ := fourPolar_twistedSum_of_dyadicRows budget K 3 7 [(1,0)] (6/5)
    (fun a ha ↦ by obtain rfl : a=(1,0) := List.mem_singleton.mp ha;norm_num) b w M c mo
  refine ⟨g,gp,e,ep,max 3 p,max B₁ B₂,?_⟩
  intro B high t' tp vol I J small big distinct
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ char _ q f ψ nt dq df sf dim _ h shift l
  have large := (le_max_left 3 p).trans_lt char
  have upper : affineDim {x | eval x (atInfinity q)=0 ∧ eval x (atInfinity f)=0}=1 := dim
  refine ⟨bad B ((le_max_right ..).trans high) t' tp vol I J small big distinct ψ nt _
    (profile _ large q f ψ nt dq df sf upper) h shift l,?_⟩
  intro noLine
  apply good B ((le_max_left ..).trans high) t' tp vol I J small big distinct ((le_max_right ..).trans_lt char)
    q f ψ nt dq df sf _ h shift l
  exact certificate _ large q f dq.le df.le (fourPolar_affineCurve_dimension q f dq df upper) noLine

end DimensionGrowth
