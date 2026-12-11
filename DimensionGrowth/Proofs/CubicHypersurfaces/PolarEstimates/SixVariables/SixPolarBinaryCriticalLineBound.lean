/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryCriticalPhase
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryCriticalFiber

/-! A nonzero affine twist along the kernel gives square-root cancellation
on all but at most one scalar slice of the actual opposite transform. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k] [Fintype k] (M : SixPolarBinaryModel k)

theorem oppositeTransform_line_bound (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (p l u t : Vec k 3) (v d : Vec k 5) (h w : Vec k 2) (zero : M.factor p=0) (nu : u≠0)
    (ker : (M.criticalMap p h).ker=k ∙ u) (sol : M.criticalMap p h t=(v,w))
    (active : dot l u+M.oppositePairing t u (p,d,h)≠0) :
    ‖M.oppositeTransform ψ p l v d h w‖≤4*(residueSize k)^6*Real.sqrt (residueSize k) := by
  classical
  let : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let y := -((2:k)⁻¹ • p)
  let center (b : k) := b⁻¹ • t+y
  let q := residueSize k
  let twist := dot l u+M.oppositePairing t u (p,d,h)
  obtain ⟨A,full⟩ := M.oppositePhase_line p l u t y d h
  let exc := -twist/A
  have nonzero {b : k} (ne : b≠exc) : b*A+twist≠0 := by
    intro eq
    by_cases az : A=0
    · exact active (by simpa [az,twist] using eq)
    apply ne
    apply (eq_div_iff az).mpr
    linear_combination eq
  let term (b x) := ψ (M.constantPhase d h p l (oppositePoint x b))
  have line (b : k) (nb : b≠0) : ∑ x∈M.criticalFiber p v h w b,term b x =
      ∑ s∈M.lineMask (center b) p u,term b (center b+s • u) := by
    rw [M.criticalFiber_image p t u v h w b nb zero ker sol]
    apply Finset.sum_image
    intro r _ s _ eq
    exact smul_left_injective k nu (add_left_cancel eq)
  have q1 : 1≤q := by simpa [q,residueSize] using (Nat.one_le_cast.mpr Fintype.card_pos : 1≤(Fintype.card k:ℝ))
  have pos : 0≤Real.sqrt q+2 := by positivity
  have each (b : k) : ‖if b=0 then (0:ℂ) else ∑ x∈M.criticalFiber p v h w b,term b x‖≤
      (Real.sqrt q+2)+(if b=exc then q else 0) := by
    by_cases nb : b=0
    · rw [ite_eq_left nb,norm_zero]
      split_ifs <;> linarith
    rw [ite_eq_right nb,line b nb]
    by_cases ne : b=exc
    · rw [ite_eq_left ne]
      apply (norm_sum_le ..).trans
      simp only [term,AddChar.norm_apply,Finset.sum_const,nsmul_eq_mul,mul_one]
      have card : ((M.lineMask (center b) p u).card:ℝ)≤q := by
        change _≤(Fintype.card k:ℝ)
        exact_mod_cast (M.lineMask (center b) p u).card_le_univ
      linarith
    rw [ite_eq_right ne,add_zero]
    have sq := M.lineMask_character_bound ψ nt odd (center b) p u
      (b*eval u (M.oppositeQuadraticMap (p,d,h))) (b*A+twist)
      (M.constantPhase d h p l (oppositePoint (center b) b)) (Or.inr (nonzero ne))
    convert sq using 1
    apply congrArg norm
    exact Finset.sum_congr rfl (fun s _ ↦ congrArg ψ (full b nb s))
  rw [M.oppositeTransform_critical ψ nt p l v d h w zero,norm_mul,norm_pow,Complex.norm_natCast]
  change q^5*‖∑ b : k,if b=0 then (0:ℂ) else ∑ x∈M.criticalFiber p v h w b,term b x‖≤_
  have qs : 1≤Real.sqrt q := (Real.one_le_sqrt.mpr q1)
  calc
    _ ≤ q^5*∑ b : k,((Real.sqrt q+2)+(if b=exc then q else 0)) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum (fun b _ ↦ each b))) (pow_nonneg (by linarith) _)
    _ = q^6*(Real.sqrt q+3) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      change q^5*(q*(Real.sqrt q+2)+q)=_
      ring
    _ ≤ q^6*(4*Real.sqrt q) := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) _)
    _ = _ := by ring

end DimensionGrowth.SixPolarBinaryModel
