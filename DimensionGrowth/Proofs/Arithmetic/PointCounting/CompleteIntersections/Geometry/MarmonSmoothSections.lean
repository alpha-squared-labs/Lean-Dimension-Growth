/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonSectionMoment
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! The passage from smooth sections to the Hooley–Katz point count,
following Hooley's moment argument in the simultaneous-section form of
Matera, Pérez and Privitelli, J. Number Theory 158 (2016), §4. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.Marmon
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Transfer the smooth projective main term back through `t` cuts.
The lower powers lost on multiplying the main term by `q^t` fit
inside the claimed error even at the endpoint `t=d`. -/
theorem projective_error_of_section (d t : ℕ) (ht : t ≤ d) {q N S C D : ℝ}
    (hq : 1 ≤ q) (hN : 0 ≤ N) (hC : 0 ≤ C)
    (count : N ≤ C*q^d) (moment : (N-q^t*S)^2 ≤ 2*N*(q^t-1))
    (sectionBound : |S - ∑ j ∈ Finset.range (d+1-t), q^j| ≤ D*q^(((d : ℝ)-t)/2)) :
    |N - ∑ j ∈ Finset.range (d+1), q^j| ≤ (Real.sqrt (2*C)+D+t)*q^(((d : ℝ)+t)/2) := by
  let P (u : ℕ) := ∑ j ∈ Finset.range u, q^j
  let h := ((d : ℝ)+t)/2
  have qp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have variance : (N-q^t*S)^2 ≤ (2*C)*q^(d+t) := moment.trans (by
    calc
      2*N*(q^t-1) ≤ 2*N*q^t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 2*(C*q^d)*q^t := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [pow_add]; ring)
  have scale : (Real.sqrt (2*C)*q^h)^2 = (2*C)*q^(d+t) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq, ← Real.rpow_add qp,
      show h+h = ((d+t : ℕ) : ℝ) by push_cast; dsimp only [h]; ring, Real.rpow_natCast]
  have dev : |N-q^t*S| ≤ Real.sqrt (2*C)*q^h :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs, scale]; exact variance)
  have rescale : q^t * q^(((d : ℝ)-t)/2) = q^h := by
    rw [←Real.rpow_natCast q t, ←Real.rpow_add qp]
    congr 1
    dsimp [h]
    ring
  have sectionError : |q^t*(S-P (d+1-t))| ≤ D*q^h := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg qp.le _)]
    calc
      _ ≤ q^t*(D*q^(((d : ℝ)-t)/2)) := mul_le_mul_of_nonneg_left sectionBound (by positivity)
      _ = _ := by rw [←rescale]; ring
  have qt : q^t ≤ q^h := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hq
    dsimp only [h]
    linarith [show (t : ℝ) ≤ d by exact_mod_cast ht]
  have tailBound : |P t| ≤ t*q^h := by
    rw [abs_of_nonneg (show 0 ≤ P t by dsimp only [P]; positivity)]
    calc
      _ ≤ ∑ _j ∈ Finset.range t, q^h := Finset.sum_le_sum fun j hj ↦
        (pow_le_pow_right₀ hq (Finset.mem_range.mp hj).le).trans qt
      _ = _ := by simp
  have geom : P (d+1) = P t + q^t * P (d+1-t) := by
    change (∑ j ∈ Finset.range (d+1), q^j) = _
    conv_lhs => rw [show d+1 = t+(d+1-t) by omega, Finset.sum_range_add]
    simp only [pow_add, P, Finset.mul_sum]
  change |N-P (d+1)| ≤ _
  rw [geom, show N - (P t + q^t*P (d+1-t)) = N-q^t*S + q^t*(S-P (d+1-t)) - P t by ring]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le ..).trans (add_le_add dev sectionError)) tailBound).trans_eq
    (by dsimp only [h]; ring))

variable {k : Type} [Field k] {n r t : ℕ}

def sectionForms (fs : Fin r → Poly k n) (A : Fin t → Vec k n) : Fin (r+t) → Poly k n :=
  Fin.append fs fun j ↦ linForm (A j)

def smoothSection (fs : Fin r → Poly k n) (A : Fin t → Vec k n) : Prop :=
  let gs := fun i ↦ geometric (sectionForms fs A i)
  affineDim (locus gs) = ↑(n-(r+t)) ∧ dimAtMost (singularCI gs) 0

theorem sectionForms_degrees (fs : Fin r → Poly k n) (A : Fin t → Vec k n) (ds : Fin r → ℕ) {b : ℕ}
    (deg : ∀ i, 1 ≤ ds i ∧ ds i ≤ b ∧ (fs i).IsHomogeneous (ds i)) :
    ∀ i, let d := Fin.append ds (fun _ : Fin t ↦ 1) i
         1 ≤ d ∧ d ≤ max 1 b ∧ (sectionForms fs A i).IsHomogeneous d := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    simpa [sectionForms] using
      (show 1 ≤ ds i ∧ ds i ≤ max 1 b ∧ (fs i).IsHomogeneous (ds i) from
        ⟨(deg i).1, (deg i).2.1.trans (le_max_right ..), (deg i).2.2⟩)
  | right j =>
    have hom : (linForm (A j)).IsHomogeneous 1 := IsHomogeneous.sum _ _ 1 fun i _ ↦ isHomogeneous_C_mul_X _ _
    simpa [sectionForms] using (show 1 ≤ 1 ∧ 1 ≤ max 1 b ∧ (linForm (A j)).IsHomogeneous 1 from
      ⟨le_rfl, le_max_left .., hom⟩)

def projectivePoints [Fintype k] (fs : Fin r → Poly k n) : Finset (Point k n) := by
  classical exact (projectiveLocus fs).toFinite.toFinset

theorem sectionForms_count [Fintype k] (fs : Fin r → Poly k n) (A : Fin t → Vec k n) :
    (projectiveLocus (sectionForms fs A)).ncard =
      sectionCard (projectivePoints fs) A := by
  classical
  let S := projectivePoints fs
  let U := S.filter fun p ↦ ∀ j, dot p.rep (A j) = 0
  have eq : projectiveLocus (sectionForms fs A) = (U : Set (Point k n)) := by
    ext p
    change (∀ i, eval p.rep (sectionForms fs A i) = 0) ↔ _
    rw [Fin.forall_fin_add]
    have value (j) : eval p.rep (linForm (A j)) = dot p.rep (A j) := by simp [linForm, dot, mul_comm]
    simp [sectionForms, U, S, value, projectivePoints, projectiveLocus, locus]
  rw [eq, Set.ncard_coe_finset]
  rfl

/-- Deligne's point estimate on geometrically smooth projective complete
intersections, including a uniform bound for the primitive middle Betti number. -/
def SmoothProjectiveEstimate : Prop :=
  ∀ n r b : ℕ, r < n → ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k],
    Fintype.card k = ringChar k → ∀ (fs : Fin r → Poly k n) (ds : Fin r → ℕ),
    (∀ i, 1 ≤ ds i ∧ ds i ≤ b ∧ (fs i).IsHomogeneous (ds i)) →
    affineDim (locus (fun i ↦ geometric (fs i))) = ↑(n-r) →
    dimAtMost (singularCI (fun i ↦ geometric (fs i))) 0 →
    |((projectiveLocus fs).ncard : ℝ) - ∑ j ∈ Finset.range (n-r), residueSize k^j| ≤
      C * residueSize k^(((n : ℝ)-r-1)/2)

/-- Effective Bertini in the form used by the moment argument. With
`t` bounding the dimension of the singular cone, at least half the
`t`-tuples cut a geometrically smooth section of the expected dimension. -/
def SmoothSectionDensityIn (fields : ℕ → ℕ → Prop) : Prop :=
  ∀ n r b : ℕ, r < n → ∃ q₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k],
    fields (Fintype.card k) (ringChar k) → q₀ < Fintype.card k → ∀ (fs : Fin r → Poly k n) (ds : Fin r → ℕ),
    (∀ i, 1 ≤ ds i ∧ ds i ≤ b ∧ (fs i).IsHomogeneous (ds i)) →
    affineDim (locus (fun i ↦ geometric (fs i))) = ↑(n-r) →
    ∀ t : ℕ, 0 < t → t < n-r-1 → dimAtMost (singularCI (fun i ↦ geometric (fs i))) t →
    Fintype.card (Fin t → Vec k n) ≤ 2*({A : Fin t → Vec k n | smoothSection fs A} : Set _).ncard

abbrev SmoothSectionDensity := SmoothSectionDensityIn (· = ·)

/-- Hooley's singular point-count estimate from smooth point counts and
smooth-section density. Only positive-dimensional smooth sections in
the indicated range require an estimate. All constants precede the field. -/
theorem projectiveEstimateIn_of_smoothSections {fields : ℕ → ℕ → Prop} {dimensions : ℕ → Prop}
    (sm : ∀ n r b : ℕ, r < n → 0 < n-r-1 → dimensions (n-r-1) →
      ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k], fields (Fintype.card k) (ringChar k) →
      ∀ (fs : Fin r → Poly k n) (ds : Fin r → ℕ), (∀ i, 1 ≤ ds i ∧ ds i ≤ b ∧ (fs i).IsHomogeneous (ds i)) →
      affineDim (locus (fun i ↦ geometric (fs i))) = ↑(n-r) → dimAtMost (singularCI (fun i ↦ geometric (fs i))) 0 →
      |((projectiveLocus fs).ncard : ℝ) - ∑ j ∈ Finset.range (n-r), residueSize k^j| ≤
        C * residueSize k^(((n : ℝ)-r-1)/2))
    (bertini : SmoothSectionDensityIn fields) : ProjectiveEstimateIn fields dimensions := by
  classical
  intro n r b hr
  let d := n-r-1
  have dimId : n-r = d+1 := by dsimp [d]; omega
  have dreal : (d : ℝ) = (n : ℝ)-r-1 := by
    have h : (d : ℝ)+1 = (n : ℝ)-r := by exact_mod_cast (by omega : (d : ℤ)+1 = (n : ℤ)-r)
    linarith
  obtain ⟨U, hU, count⟩ := projectiveLocus_upper n r b
  obtain ⟨q₀, density⟩ := bertini n r b hr
  let J := {j : Fin (n-r) // 0 < n-(r+j)-1 ∧ dimensions (n-(r+j)-1)}
  choose D hD cut using fun j : J ↦ sm n (r+j.val) (max 1 b) (by have := j.val.isLt; omega) j.property.1 j.property.2
  let B := ∑ j, D j
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ ↦ hD i)
  have inB (j : J) : D j ≤ B := Finset.single_le_sum (fun i _ ↦ hD i) (Finset.mem_univ j)
  let W := ((q₀ : ℝ)+1)^n
  have big : 1 ≤ (q₀ : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) q₀]
  have w : 1 ≤ W := one_le_pow₀ big
  let E := (U+n)*W
  let C := E + Real.sqrt (2*U) + B+n
  have hE : 0 ≤ E := mul_nonneg (by positivity) (zero_le_one.trans w)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro k _ _ prime fs ds deg hd t range hs
  let q := residueSize k
  let N := ((projectiveLocus fs).ncard : ℝ)
  let H := ((d : ℝ)+t)/2
  have q1 : 1 ≤ q := by
    change (1 : ℝ) ≤ (Fintype.card k : ℝ)
    exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := k))
  have qp := zero_lt_one.trans_le q1
  have qH : 1 ≤ q^H := Real.one_le_rpow q1 (by dsimp only [H]; positivity)
  have posH : 0 ≤ q^H := zero_le_one.trans qH
  have du : d ≤ n := by dsimp [d]; omega
  have upper : N ≤ U*q^d := count k fs ds d (fun i ↦ (deg i).2)
    (dimAtMost_of_affineDim_le _ ((dimId ▸ hd).le))
  rw [← dreal, dimId]
  change |N - ∑ j ∈ Finset.range (d+1), q^j| ≤ C*q^H
  by_cases coarse : d ≤ t ∨ Fintype.card k ≤ q₀
  · have pbound : (∑ j ∈ Finset.range (d+1), q^j) ≤ n*q^d := by
      calc
        _ ≤ ∑ _j ∈ Finset.range (d+1), q^d := Finset.sum_le_sum fun j hj ↦
          pow_le_pow_right₀ q1 (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        _ ≤ _ := by
          simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
            mul_le_mul_of_nonneg_right (show ((d+1 : ℕ) : ℝ) ≤ n by exact_mod_cast (by omega : d+1 ≤ n)) (pow_nonneg qp.le d)
    have scale : q^d ≤ W*q^H := by
      rcases coarse with hi|small
      · apply le_trans _ (le_mul_of_one_le_left posH w)
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le q1
        dsimp only [H]
        linarith [show (d : ℝ) ≤ t by exact_mod_cast hi]
      · apply le_trans _ (le_mul_of_one_le_right (zero_le_one.trans w) qH)
        apply (pow_le_pow_left₀ qp.le (b := (q₀ : ℝ)+1) ?_ d).trans
          (pow_le_pow_right₀ big du)
        change (Fintype.card k : ℝ) ≤ (q₀ : ℝ)+1
        linarith [show (Fintype.card k : ℝ) ≤ q₀ by exact_mod_cast small]
    have estimate := (abs_sub N (∑ j ∈ Finset.range (d+1), q^j)).trans
      (add_le_add (by rwa [abs_of_nonneg (Nat.cast_nonneg _)] : |N| ≤ U*q^d)
        (by rwa [abs_of_nonneg (Finset.sum_nonneg (fun j _ ↦ pow_nonneg qp.le j))] : _ ≤ (n : ℝ)*q^d))
    calc
      _ ≤ (U+n)*q^d := estimate.trans_eq (add_mul ..).symm
      _ ≤ (U+n)*(W*q^H) := mul_le_mul_of_nonneg_left scale (by positivity)
      _ ≤ _ := by
        rw [←mul_assoc]
        apply mul_le_mul_of_nonneg_right _ posH
        dsimp only [C, E]
        linarith [Real.sqrt_nonneg (2*U), Nat.cast_nonneg (α := ℝ) n]
  push Not at coarse
  have selected : dimensions (n-(r+t)-1) := by
    rwa [show n-(r+t)-1 = n-r-1-t by omega]
  let j : J := ⟨⟨t,by omega⟩,by change 0 < n-(r+t)-1; omega,selected⟩
  have cBound : Real.sqrt (2*U)+D j+t ≤ C := by
    dsimp only [C]
    linarith [inB j, show (t : ℝ) ≤ n by exact_mod_cast (by omega : t ≤ n)]
  by_cases zero : t = 0
  · let z : J := ⟨⟨0,by omega⟩,by change 0 < n-(r+0)-1; omega,by simpa only [zero] using selected⟩
    have hs0 : dimAtMost (singularCI (fun i ↦ geometric (fs i))) 0 := by
      simpa only [zero, Nat.cast_zero] using hs
    have hh := cut z k prime fs ds (fun i ↦ ⟨(deg i).1, (deg i).2.1.trans (le_max_right ..), (deg i).2.2⟩) hd
      hs0
    have ex : ((n : ℝ)-(r+↑z.val : ℕ)-1)/2 = H := by
      simp [z, H, zero, dreal]
    rw [ex, show n-(r+↑z.val) = d+1 by change n-(r+0) = d+1; omega] at hh
    apply hh.trans (mul_le_mul_of_nonneg_right _ posH)
    dsimp only [C]
    linarith [inB z, Real.sqrt_nonneg (2*U), Nat.cast_nonneg (α := ℝ) n]
  · let S := projectivePoints fs
    let G := ({A : Fin t → Vec k n | smoothSection fs A} : Set _).toFinite.toFinset
    have dense : Fintype.card (Fin t → Vec k n) ≤ 2*G.card := by
      change Fintype.card _ ≤ 2*(_ : Set (Fin t → Vec k n)).toFinite.toFinset.card
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      exact density k prime coarse.2 fs ds deg hd t (by omega) coarse.1 hs
    obtain ⟨A, good, moment⟩ := exists_section_of_half S G dense
    have ok : smoothSection fs A := (Set.Finite.mem_toFinset _).mp good
    have result := cut j k prime (sectionForms fs A) (Fin.append ds (fun _ : Fin t ↦ 1))
      (sectionForms_degrees fs A ds deg) ok.1 ok.2
    have dslice : n-(r+↑j.val) = d+1-t := by dsimp only [j]; omega
    have eslice : ((n : ℝ)-(r+↑j.val : ℕ)-1)/2 = ((d : ℝ)-t)/2 := by
      dsimp only [j]
      push_cast
      rw [dreal]
      ring
    rw [sectionForms_count, dslice, eslice] at result
    have card : (S.card : ℝ) = N := by
      dsimp only [N, S, projectivePoints]
      exact_mod_cast (Set.ncard_eq_toFinset_card (projectiveLocus fs) (Set.toFinite _)).symm
    rw [card] at moment
    exact (projective_error_of_section d t coarse.1.le q1 (Nat.cast_nonneg _) hU upper moment result).trans
      (mul_le_mul_of_nonneg_right cBound posH)

/-- The affine complete-intersection estimate over prime fields. -/
theorem projectiveEstimate_of_smoothSections (sm : SmoothProjectiveEstimate) (bertini : SmoothSectionDensity) :
    ProjectiveEstimate := by
  have h := projectiveEstimateIn_of_smoothSections (dimensions := fun _ ↦ True)
    (fun n r b hr _ _ ↦ sm n r b hr) bertini
  intro n r b hr
  obtain ⟨C,hC,est⟩ := h n r b hr
  exact ⟨C,hC,fun k _ _ p fs ds deg dim t ↦ est k p fs ds deg dim t trivial⟩

end DimensionGrowth.Marmon
