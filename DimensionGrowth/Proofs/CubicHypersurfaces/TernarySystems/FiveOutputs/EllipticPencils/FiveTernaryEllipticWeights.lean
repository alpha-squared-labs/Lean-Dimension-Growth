/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticPencil
public import DimensionGrowth.Proofs.WeilTheory.Curves.OddEllipticHasse
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FourthMomentOrthogonality

/-! Weights of the two roots of the individual Frobenius polynomial and
the complete second moment in the additive character of the elliptic pencil. -/

public noncomputable section
open scoped Classical ComplexConjugate
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k]

/-- The two roots of the actual point-count polynomial have absolute value
`√q`. The same statement can be applied after every finite extension. -/
theorem oddWeierstrass_weilPair (odd : ringChar k ≠ 2) (W : WeierstrassCurve k) [W.IsElliptic] :
    ∃ α β : ℂ, α+β = W.frobeniusTrace ∧ α*β = (Fintype.card k:ℂ) ∧
      ‖α‖ = Real.sqrt (residueSize k) ∧ ‖β‖ = Real.sqrt (residueSize k) := by
  let a : ℝ := W.frobeniusTrace
  let q := residueSize k
  have hasse : |a| ≤ 2*Real.sqrt q := oddWeierstrass_hasse odd W
  have qp : 0 ≤ q := Nat.cast_nonneg _
  have s := sq_le_sq₀ (abs_nonneg a) (mul_nonneg (by norm_num) (Real.sqrt_nonneg q)) |>.mpr hasse
  rw [sq_abs, mul_pow, Real.sq_sqrt qp] at s
  have good : 0 ≤ q-(a/2)^2 := by linarith only [s]
  let α : ℂ := ⟨a/2, Real.sqrt (q-(a/2)^2)⟩
  have sq : Complex.normSq α = q := by
    change a/2*(a/2) + Real.sqrt (q-(a/2)^2)*Real.sqrt (q-(a/2)^2) = q
    rw [Real.mul_self_sqrt good]
    ring
  have nrm : ‖α‖ = Real.sqrt q :=
    by rw [←sq, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨α,conj α,?_,?_,nrm,?_⟩
  · rw [Complex.add_conj]
    apply Complex.ext <;> simp [α,a] <;> ring
  · rw [Complex.mul_conj,sq]
    simp [q,residueSize]
  · simpa only [Complex.norm_conj] using nrm

private theorem scalarParseval (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (g : k → ℂ) :
    ∑ b : k, ‖∑ t : k, ψ (b*t)*g t‖^2 = residueSize k * ∑ t, ‖g t‖^2 := by
  let e : Vec k 1 ≃ k := Equiv.funUnique (Fin 1) k
  have ft (l : Vec k 1) :
      singleFT ψ (fun x : Vec k 1 ↦ g (e x)) l = ∑ t : k, ψ (e l*t)*g t := by
    unfold singleFT
    rw [← e.sum_comp (fun t ↦ ψ (e l*t)*g t)]
    apply Finset.sum_congr rfl fun x _ ↦ ?_
    simp [e,dot,mul_comm]
  apply Complex.ofReal_injective
  have h := fourierParseval ψ nt (fun x : Vec k 1 ↦ g (e x))
  simp only [ft, pow_one, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  rw [← e.sum_comp (fun b ↦ ‖∑ t : k,ψ (b*t)*g t‖^2), ← e.sum_comp (fun t ↦ ‖g t‖^2)]
  simpa only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, residueSize,
    Complex.ofReal_natCast]
    using h

/-- For each fixed triple of original parameters the mean square of the
elliptic Fourier coefficient over all character scalings is at most `4q²`.
The zero scaling is included. -/
theorem fiveTernary_fixedSquareCurve_characterMoment (odd : ringChar k ≠ 2) (m d e : k)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    ∑ b : k, ‖∑ t : k with (fixedSquareDoubleCover m d e t).curve.IsElliptic,
      ψ (b*t)*((fixedSquareDoubleCover m d e t).curve.frobeniusTrace:ℂ)‖^2 ≤ 4*residueSize k^3 := by
  let W (t : k) := (fixedSquareDoubleCover m d e t).curve
  let g (t : k) : ℂ := if (W t).IsElliptic then (W t).frobeniusTrace else 0
  have point (t : k) : ‖g t‖^2 ≤ 4*residueSize k := by
    by_cases h : (W t).IsElliptic
    · simp only [g,h,ite_true]
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      have z := oddWeierstrass_hasse odd (W t)
      have s := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mpr z
      have qpos : 0 ≤ residueSize k := Nat.cast_nonneg _
      simpa only [mul_pow,Real.sq_sqrt qpos,show (2:ℝ)^2=4 by norm_num] using s
    · simp only [g,h,ite_false,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have masked (b : k) : (∑ t : k with (W t).IsElliptic, ψ (b*t)*((W t).frobeniusTrace:ℂ)) =
      ∑ t : k, ψ (b*t)*g t := by
    simp only [Finset.sum_filter,g,mul_ite,mul_zero]
  change (∑ b : k, ‖∑ t : k with (W t).IsElliptic, ψ (b*t)*((W t).frobeniusTrace:ℂ)‖^2) ≤ _
  simp_rw [masked]
  rw [scalarParseval ψ nt]
  calc
    _ ≤ residueSize k * ∑ _t : k, 4*residueSize k :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ point t) (Nat.cast_nonneg _)
    _ = _ := by simp [residueSize]; ring

end DimensionGrowth
