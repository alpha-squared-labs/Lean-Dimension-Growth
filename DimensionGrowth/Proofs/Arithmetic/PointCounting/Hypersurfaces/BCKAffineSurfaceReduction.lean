/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.EffectiveTernaryBoxSlices
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.BCKIntermediateDegrees
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! A single arithmetic estimate for ternary affine surfaces suffices for the
full BCK count. Polynomial losses in the surface degree and in the graph
coordinate change become fixed logarithmic powers on the intermediate range. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

/-- Only the fixed number field and the lower cutoff may enter the constants
and exponents. The degree of the three-variable equation may vary. -/
def polynomialAffineSurfaceBound (K : Type) [Field K] [NumberField K] (D : ℕ) : Prop :=
  ∃ (A : ℝ) (q κ : ℕ), 0 < A ∧ ∀ {d : ℕ} (f : Poly K 3) (T : ℝ), D<d →
    f.totalDegree=d → geoForm d (homogeneousComponent d f) → 2≤T →
      CardBound (zeroBox f T) (A*((d:ℝ)+1)^q*T*(Real.log (3*T))^κ)

/-- The strong published-counting statement follows from polynomial degree
control for a three-variable affine surface, for degrees above any fixed
cutoff. The implicit constants and the degree exponent in that input need
not be uniform in the number field. -/
theorem publishedCounting_of_polynomialAffineSurfaces (D : ℕ) (cutoff : 3≤D)
    (surfaces : ∀ (K : Type) [Field K] [NumberField K], polynomialAffineSurfaceBound K D) :
    Claim.publishedCounting := by
  apply publishedCounting_of_intermediateDegrees D cutoff
  intro K _ _ n two
  obtain ⟨s,rfl⟩ : ∃ s, n=s+1 := ⟨n-1,by omega⟩
  obtain ⟨A,q,κ,ap,affine⟩ := surfaces K
  obtain ⟨C,co,project⟩ := effectiveProjective_of_ternaryCount K s
  let n := s+1
  let r := finrank ℚ K
  let h := 4*((n:ℝ)+1)*(n+2)+1
  let H := (3:ℝ)^r
  let E := C*(6*h^3)^r
  let w := n*3*r
  let Z := H^s*A*h^q*E^(s+1)*(1+E)^κ
  let μ := n*q + w*(s+1) + (w+1)*κ
  have hn : 0≤(n:ℝ) := Nat.cast_nonneg n
  have ho : 1≤h := by dsimp only [h]; nlinarith only [hn,sq_nonneg (n:ℝ)]
  have hp := zero_lt_one.trans_le ho
  have eo : 1≤E := by
    apply one_le_mul_of_one_le_of_one_le co (one_le_pow₀ _)
    linarith only [one_le_pow₀ ho (n:=3)]
  have ep := zero_lt_one.trans_le eo
  have zp : 0<Z := by dsimp only [Z,H]; positivity
  refine ⟨Z,μ,zp,?_⟩
  intro d F B geo big four beyond threshold
  have arity : (s+1)+2=3+s := by omega
  rw [←arity] at project
  let L := Real.log (3*B)
  let J := ((d+1)*d+1)*d
  let M := C*(6*(J:ℝ)+6)^r
  let T := M*B
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have oneLog : 1+Real.log B≤L := by
    dsimp only [L]
    rw [Real.log_mul (by norm_num) bp.ne']
    linarith [Real.log_three_gt_d9]
  have lo : 1≤L := (le_add_of_nonneg_right (Real.log_nonneg bo)).trans oneLog
  have dn : 0≤(d:ℝ) := Nat.cast_nonneg d
  have capped : (d:ℝ) ≤ (h-1) * L^n := by
    refine threshold.trans ?_
    change 4*((↑(s+1:ℕ):ℝ)+1)*((s+1:ℕ)+2)*(1+Real.log B)^(s+1) ≤ _
    rw [show h-1=4*((n:ℝ)+1)*(n+2) by dsimp [h]; ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [Real.log_nonneg bo]) oneLog n) (by positivity)
  have degreeBound : (d:ℝ)+1 ≤ h*L^n := by
    linarith only [capped,one_le_pow₀ lo (n:=n)]
  have cubic : 6*(J:ℝ)+6 ≤ 6*((d:ℝ)+1)^3 := by
    dsimp only [J]
    push_cast
    nlinarith only [dn,sq_nonneg (d:ℝ)]
  have oneM : 1≤M := by
    dsimp only [M]
    exact one_le_mul_of_one_le_of_one_le co (one_le_pow₀ (by linarith only [Nat.cast_nonneg J (α:=ℝ)]))
  have mpos := zero_lt_one.trans_le oneM
  have mBound : M ≤ E*L^w := calc
    _ ≤ C * (6*(h*L^n)^3)^r := by
      dsimp only [M]
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans co)
      apply pow_le_pow_left₀ (by positivity)
      exact cubic.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) degreeBound 3) (by norm_num))
    _ = _ := by dsimp only [E,w]; simp only [mul_pow,←pow_mul]; ring
  have tBig : 2 ≤ T := big.trans (le_mul_of_one_le_left bp.le oneM)
  have tp : 0<T := by linarith
  have tBound : T ≤ E*L^w*B := mul_le_mul_of_nonneg_right mBound bp.le
  have logBound : Real.log (3*T) ≤ (1+E)*L^(w+1) := by
    rw [show 3*T=(3*B)*M by dsimp only [T]; ring,Real.log_mul (by positivity) mpos.ne']
    change L+Real.log M ≤ _
    have logM := (Real.log_le_self mpos.le).trans mBound
    have l1 : L ≤ L^(w+1) := by simpa only [pow_one] using pow_le_pow_right₀ lo (by omega : 1≤w+1)
    have lw := pow_le_pow_right₀ lo (Nat.le_succ w)
    calc
      _ ≤ L^(w+1) + E*L^(w+1) := add_le_add l1 (logM.trans (mul_le_mul_of_nonneg_left lw ep.le))
      _ = _ := by ring
  let U := A*((d:ℝ)+1)^q*T*(Real.log (3*T))^κ
  have ltlog : 0≤Real.log (3*T) := Real.log_nonneg (by linarith)
  have posU : 0≤U := by dsimp only [U]; positivity
  have small := project F B geo (by omega) big U posU (fun f df hf ↦ affine f T beyond df hf tBig)
  apply small.weaken
  have final : (H*T)^s*U ≤ Z*B^(s+1)*L^μ := calc
    _ = H^s * A * ((d:ℝ)+1)^q * T^(s+1) * (Real.log (3*T))^κ := by
      dsimp only [U]; rw [mul_pow,pow_succ]; ring
    _ ≤ H^s * A * (h*L^n)^q * (E*L^w*B)^(s+1) * ((1+E)*L^(w+1))^κ := by
      gcongr
    _ = _ := by dsimp only [Z,μ]; simp only [mul_pow,←pow_mul,pow_add]; ring
  exact final.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right zp.le (one_le_pow₀ (by exact_mod_cast (show 1≤d by omega) : (1:ℝ)≤d)))
    (pow_nonneg bp.le _)) (pow_nonneg (zero_le_one.trans lo) _))

end DimensionGrowth
