/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankRealization

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphAmplitude
public import DimensionGrowth.Statements.FiniteModels

/-! The rational Gauss phase in the original three integration variables
and with the three original frequencies of `Claim.regularTernaryCentre`. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.RegularTernaryCentre

variable {k : Type} [Field k] {m : ℕ}
local notation "K" => Alg k

@[expose] def phase (A : Mat K m) (b : Fin m → Poly K 3) (c : Poly K 3)
    (v : Vec K m) (σ a d : K) : Phase k 3 3 where
  domain _ := {t | t 0 * (t 0-a) * (t 0-d) ≠ 0}
  value l t := σ * eval t c + dot l t - quad A (fun i ↦ σ * eval t (b i) + v i) / (σ*t 0)
  unit _ t := t 0 ^ m

private theorem fractionGraph {L : Type} [Field L] {n : ℕ} (D Q P : Poly L n) (f : Vec L n → L)
    (nz : ∀ x, eval x D ≠ 0 → eval x Q ≠ 0)
    (rep : ∀ x, eval x D ≠ 0 → f x * eval x Q = eval x P) :
    ∃ b, complexity (functionGraph {x | eval x D ≠ 0} f) b := by
  let lift := rename (Fin.castAdd 1 : Fin n → Fin (n+1)) (R := L)
  let G : Chart L (n+1) := ⟨[X (Fin.last n) * lift Q - lift P],[lift D]⟩
  obtain ⟨b,bound⟩ := G.exists_bound
  refine ⟨(n+1)+b+1,?_⟩
  convert Chart.complexity_carrier bound using 1
  ext y
  let x := front (n := 1) y
  change (eval x D ≠ 0 ∧ y (Fin.last n) = f x) ↔ y ∈ G.carrier
  have test (T : Poly L n) : eval y (lift T) = eval x T := eval_rename ..
  simp only [G, Chart.carrier, Set.mem_ofPred_eq, List.mem_singleton, forall_eq, eval_sub, eval_mul, eval_X, test,
    sub_eq_zero]
  constructor
  · rintro ⟨hd,h⟩
    exact ⟨h ▸ rep x hd, hd⟩
  · rintro ⟨eq,hd⟩
    exact ⟨hd, mul_right_cancel₀ (nz x hd) (eq.trans (rep x hd).symm)⟩

/-- The mask, the rational phase and the quadratic unit satisfy bounded
constructible complexity and regularity over the algebraic closure. -/
theorem phase_bounded (A : Mat K m) (b : Fin m → Poly K 3) (c : Poly K 3)
    (v : Vec K m) (σ a d : K) (hσ : σ ≠ 0) : ∃ B, (phase A b c v σ a d).bounded B := by
  let t : Fin 3 → Poly K (3+3) := fun i ↦ X (i.natAdd 3)
  let l : Fin 3 → Poly K (3+3) := fun i ↦ X (i.castAdd 3)
  let Q := C σ * t 0
  let D := t 0 * (t 0 - C a) * (t 0 - C d)
  let J := rename (Fin.natAdd 3 : Fin 3 → Fin (3+3)) (R := K)
  let h : Fin m → Poly K (3+3) := fun i ↦ C σ * J (b i) + C (v i)
  let P := (C σ * J c + ∑ i, l i * t i) * Q -
    ∑ i, h i * ∑ j, C (A i j) * h j
  let Z := phase A b c v σ a d
  let W : Set (Vec K (3+3)) := {x | eval x D ≠ 0}
  have mask : joint Z.domain = W := by ext x; simp [joint,Z,phase,W,D,t]
  have h0 (x : Vec K (3+3)) (hd : eval x D ≠ 0) : back (m := 3) x 0 ≠ 0 := by
    simpa [D,t,back] using (show eval x (t 0) ≠ 0 from
      fun e ↦ hd (by simp [D,e]))
  have denom (x) (hd : eval x D ≠ 0) : eval x Q ≠ 0 := by
    simpa [Q, t, back] using mul_ne_zero hσ (h0 x hd)
  have pull (x : Vec K (3+3)) (B : Poly K 3) : eval x (J B) = eval (back x) B := eval_rename ..
  have rep (x : Vec K (3+3)) (hd : eval x D ≠ 0) :
      Z.value (front x) (back x) * eval x Q = eval x P := by
    have nzd : σ * x ((0 : Fin 3).natAdd 3) ≠ 0 := mul_ne_zero hσ (h0 x hd)
    simp only [Z,phase,P,Q,h,eval_sub,eval_add,eval_mul,eval_C,eval_sum,pull,t,l,eval_X,
      quad,Matrix.mulVec,dotProduct,dot,front,back,sub_mul,div_mul_cancel₀ _ nzd]
  have unit (x : Vec K (3+3)) : Z.unit (front x) (back x) = eval x ((t 0)^m) := by
    simp [Z,phase,t,back]
  let C₀ : Chart K (3+3) := ⟨[],[D]⟩
  obtain ⟨b₀,sz⟩ := C₀.exists_bound
  have dom : W = C₀.carrier := by ext x; simp [W,C₀,Chart.carrier]
  have cx := dom ▸ Chart.complexity_carrier sz
  obtain ⟨b₁,cv⟩ := fractionGraph D Q P _ denom rep
  obtain ⟨b₂,cu⟩ := fractionGraph D 1 ((t 0)^m) (fun x ↦ Z.unit (front x) (back x))
    (by simp) (by intro x _; simpa using unit x)
  let B := max (3+3+b₀+1) (max b₁ b₂)
  refine ⟨B,?_⟩
  change complexity (joint Z.domain) B ∧ complexity (functionGraph (joint Z.domain) _) B ∧
    complexity (functionGraph (joint Z.domain) _) B ∧ regOn (joint Z.domain) _ ∧ regOn (joint Z.domain) _ ∧ _
  rw [mask]
  refine ⟨cx.enlarge (le_max_left ..),cv.enlarge ((le_max_left ..).trans (le_max_right ..)),
    cu.enlarge ((le_max_right ..).trans (le_max_right ..)),?_,?_,?_⟩
  · exact fun x hx ↦ ⟨P,Q,denom x hx,fun y hy _ ↦ rep y hy⟩
  · refine fun x _ ↦ ⟨(t 0)^m,1,by simp,fun y _ _ ↦ ?_⟩
    change Z.unit (front y) (back y) * eval y (1 : Poly K 6) = _
    rw [map_one,mul_one,unit]
  · exact fun x hx ↦ pow_ne_zero _ (h0 x hx)

/-- The original rank vanishes in every degree above six, for every
frequency and every odd residue characteristic. -/
theorem rank_above_six [Fintype k] (odd : ringChar k ≠ 2) (A : Mat K m)
    (b : Fin m → Poly K 3) (c : Poly K 3) (v : Vec K m) (σ a d : K) (hσ : σ ≠ 0)
    (ψ : AddChar k ℂ) (l : Vec K 3) (i : ℕ) (hi : 6 < i) :
    referenceEtale.rank (phase A b c v σ a d) ψ l i = 0 := by
  obtain ⟨B,size⟩ := phase_bounded A b c v σ a d hσ
  apply geometricGraphRanks_above_dimension referenceEtaleGraphSeed geometricCoefficientEmbedding _ size l odd ψ
    (d := 3) _ hi
  exact (affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ _)

/-- In the codimension clause of `Claim.regularTernaryCentre` only degrees four, five and six
require a support estimate. This uses the original reference rank. -/
theorem support_of_middle [Fintype k] (odd : ringChar k ≠ 2) (A : Mat K m)
    (b : Fin m → Poly K 3) (c : Poly K 3) (v : Vec K m) (σ a d : K) (hσ : σ ≠ 0)
    (ψ : AddChar k ℂ)
    (middle : ∀ i, 4 ≤ i → i ≤ 6 →
      codimAtLeast {l | referenceEtale.rank (phase A b c v σ a d) ψ l i ≠ 0} (i-3)) :
    ∀ i, codimAtLeast {l | referenceEtale.rank (phase A b c v σ a d) ψ l i ≠ 0} (i-3) := by
  intro i
  rcases le_or_gt i 3 with lo | lo
  · rw [Nat.sub_eq_zero_of_le lo]
    exact Or.inr ⟨Nat.zero_le _,(affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ _)⟩
  rcases le_or_gt i 6 with hi | hi
  · exact middle i lo hi
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun l h ↦ h (rank_above_six odd A b c v σ a d hσ ψ l i hi))

end DimensionGrowth.RegularTernaryCentre
