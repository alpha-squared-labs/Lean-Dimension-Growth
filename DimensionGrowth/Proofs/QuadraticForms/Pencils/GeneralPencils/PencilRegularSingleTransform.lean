/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointQuadraticBlock
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import Mathlib.Algebra.MvPolynomial.Eval

/-! The one-scalar row of `Claim.pencilRows` on the original determinant mask. -/
public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth.Pencil

/-- Over every odd finite field, every regular slice costs at most q^(m/2),
uniformly in its affine part and the original frequency, including zero. -/
theorem regularSingleTransform {k : Type} [Field k] [Fintype k] {m : ℕ} (P : Pencil k m)
    (F : Poly k (m+2)) (model : ∀ x, eval x F = quad (P.matrix (back x)) (front x) +
      dot (fun i ↦ eval (back x) (P.b i)) (front x) + eval (back x) P.C)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (l : Vec k (m+2)) :
    ‖singleFT ψ (centered F {x | (P.matrix (back x)).det ≠ 0}) l‖ ≤ residueSize k^((m:ℝ)/2+2) := by
  classical
  let q := residueSize k
  have pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let slice (t : Vec k 2) : Poly k m := aeval (Fin.append X (fun i ↦ MvPolynomial.C (t i))) F
  have values (x : Vec k m) (t : Vec k 2) : eval x (slice t) = eval (Fin.append x t) F := by
    change aeval x (aeval _ F) = aeval (Fin.append x t) F
    rw [comp_aeval_apply]
    congr 2
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  have head (x : Vec k m) (t : Vec k 2) : front (Fin.append x t) = x := funext (Fin.append_left x t)
  have tail (x : Vec k m) (t : Vec k 2) : back (Fin.append x t) = t := funext (Fin.append_right x t)
  have each (t : Vec k 2) (det : (P.matrix t).det ≠ 0) :
      ‖singleFT ψ (centered (slice t) Set.univ) (front l)‖ ≤ q^((m:ℝ)/2) := by
    apply centeredFT_of_phase_bounds ψ nt _ _ _ (Real.rpow_nonneg pos.le _)
    intro b nb
    let v := b • (fun i ↦ eval t (P.b i)) + front (n:=2) l
    have phase (x : Vec k m) : b * eval x (slice t) + dot (front l) x =
        (b * quad (P.matrix t) x + dot v x) + b * eval t P.C := by
      rw [values,model,head,tail]
      change _ = (b * _ + (b • _ + _) ⬝ᵥ x) + _
      rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
      change b * (_ + _ + _) + _ = (b * _ + (b * _ + _)) + _
      dsimp only [dot,dotProduct]
      ring
    simp only [phase,AddChar.map_add_eq_mul,← Finset.sum_mul,norm_mul,AddChar.norm_apply,mul_one]
    have gauss := nonsingularScaledQuadratic_norm ψ nt odd (P.matrix t)
      ((P.sym₀.smul _).add (P.sym₁.smul _)) ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)) b nb v
    simpa only [phaseSum,Set.mem_univ,ite_true,AddChar.map_add_eq_mul] using gauss.le
  unfold singleFT
  rw [← (Fin.appendEquiv (α:=k) m 2).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply (norm_sum_le ..).trans
  have cutoff (t : Vec k 2) :
      ‖∑ x : Vec k m, centered F {z | (P.matrix (back z)).det ≠ 0} (Fin.append x t) *
        ψ (dot l (Fin.append x t))‖ ≤ q^((m:ℝ)/2) := by
    by_cases det : (P.matrix t).det = 0
    · simpa only [centered,Set.mem_ofPred_eq,tail,det,ne_self_iff_false,ite_false,zero_mul,
        Finset.sum_const_zero,norm_zero] using (Real.rpow_nonneg pos.le ((m:ℝ)/2))
    have mask (x : Vec k m) : centered F {z | (P.matrix (back z)).det ≠ 0} (Fin.append x t) =
        centered (slice t) Set.univ x := by simp [centered,tail,det,values]
    have freq (x : Vec k m) : dot l (Fin.append x t) = dot (front l) x + dot (back l) t := by
      simp [dot,Fin.sum_univ_add,front,back]
    simp only [mask,freq,AddChar.map_add_eq_mul,← mul_assoc,← Finset.sum_mul,norm_mul,AddChar.norm_apply,mul_one]
    exact each t det
  apply (Finset.sum_le_sum fun t _ ↦ cutoff t).trans_eq
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Vec, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [Real.rpow_add pos]
  simp [q,residueSize,mul_comm]

end DimensionGrowth.Pencil
