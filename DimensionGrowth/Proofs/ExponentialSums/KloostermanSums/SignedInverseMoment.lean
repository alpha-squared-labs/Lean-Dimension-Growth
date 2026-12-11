/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.TwoOutputMoment

/-! Separate the uniform Gauss contribution before taking the norm of
the zero reciprocal-difference sum. Cancellation within that sum is
needed when there is only one binary square output. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical ComplexConjugate
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

def inverseMomentQuartet (ψ : AddChar k ℂ) (A : Mat k 6) (b : Fin 6 → Poly k 2) (c : Poly k 3)
    (σ ρ p : k) (t : MomentTriple k) : ℂ :=
  let g := inverseMomentWeight ψ A b c σ ρ p
  let (x,y,z) := t
  ∑ v, (g v x * g v y) * conj (g v z * g v (x+y-z))

def zeroInverseQuartet (ψ : AddChar k ℂ) (A : Mat k 6) (b : Fin 6 → Poly k 2) (c : Poly k 3)
    (σ ρ p : k) (t : MomentTriple k) : ℂ :=
  if signedDifference (fun x ↦ (x 0)⁻¹) t.1 t.2.1 t.2.2 = 0 then
    inverseMomentQuartet ψ A b c σ ρ p t else 0

/-- In the zero inverse-difference term the six remaining frequencies
contribute q⁶ or vanish by exact linear orthogonality. The surviving
constant is retained as a character value. -/
theorem zeroInverseQuartet_exact (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1) (A : Mat k 6)
    (b : Fin 6 → Poly k 2) (c : Poly k 3) (σ ρ p : k) (hs : σ ≠ 0) (two : (2:k) ≠ 0)
    (sym : A.IsSymm) (det : A.det ≠ 0) (hb : ∀ i, (b i).IsHomogeneous 2) (x y z : Vec k 3) :
    zeroInverseQuartet ψ A b c σ ρ p (x,y,z) =
      if (momentMask ρ p x ∧ momentMask ρ p y ∧ momentMask ρ p z ∧ momentMask ρ p (x+y-z)) ∧
        signedDifference (fun t ↦ (t 0)⁻¹) x y z = 0 ∧
        (binaryMomentRows b).mulVec (momentTensorDifference x y z) = 0 then
        (Fintype.card k : ℂ)^6 * ψ (signedDifference (inverseMomentPhase A b c σ 0) x y z)
      else 0 := by
  classical
  have inj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr det))
  have freq : momentLinearFrequency A (binaryMomentRows b) x y z = 0 ↔
      (binaryMomentRows b).mulVec (momentTensorDifference x y z) = 0 := by
    change (-2:k) • A.mulVec _ = 0 ↔ _
    rw [smul_eq_zero,or_iff_right (neg_ne_zero.mpr two),← Matrix.mulVec_zero A,inj.eq_iff]
    rw [Matrix.mulVec_zero]
  have signed := inverseMomentPhase_signedQuartet ψ A b c σ ρ p hs sym hb x y z
  change inverseMomentQuartet ψ A b c σ ρ p (x,y,z) = _ at signed
  unfold zeroInverseQuartet
  dsimp only
  rw [signed]
  by_cases inv : signedDifference (fun t ↦ (t 0)⁻¹) x y z = 0
  · by_cases keep : momentMask ρ p x ∧ momentMask ρ p y ∧ momentMask ρ p z ∧ momentMask ρ p (x+y-z)
    · simp only [inv,keep,ite_true,true_and,neg_zero,zero_div,zero_mul,zero_add,phaseSum,Set.mem_univ,
        sum_char_dot ψ nontriv,freq]
      split <;> simp [mul_comm]
    · simp [keep,inv]
  · simp [inv]

theorem inverseMoment_signedReduction (gauss : Claim.inverseDifference)
    (ψ : AddChar k ℂ) (A : Mat k 6) (b : Fin 6 → Poly k 2) (c : Poly k 3) (σ ρ p : k)
    (char : ringChar k ≠ 2) (nontriv : ψ ≠ 1) (hs : σ ≠ 0) (sym : A.IsSymm) (det : A.det ≠ 0)
    (hb : ∀ i, (b i).IsHomogeneous 2) :
    (∑ v : Vec k 6, ∑ l : Vec k 3, ‖inverseSum ψ A b c σ ρ p v l‖^4) ≤ residueSize k^15 +
      residueSize k^3 * ‖∑ t, zeroInverseQuartet ψ A b c σ ρ p t‖ := by
  classical
  let q := residueSize k
  have hq : 0 ≤ q := by unfold q residueSize; positivity
  let g := inverseMomentWeight ψ A b c σ ρ p
  let term := inverseMomentQuartet ψ A b c σ ρ p
  let zero := zeroInverseQuartet ψ A b c σ ρ p
  let Δ := signedDifference (k := k) (n := 3) (fun x ↦ (x 0)⁻¹)
  let high (t : MomentTriple k) : ℂ := if Δ t.1 t.2.1 t.2.2 = 0 then 0 else term t
  let u := momentLinearFrequency A (binaryMomentRows b)
  let normBound (t : MomentTriple k) : ℝ := if Δ t.1 t.2.1 t.2.2 = 0 then 0 else
    ‖phaseSum ψ Set.univ (fun v ↦ -Δ t.1 t.2.1 t.2.2 / σ * quad A v + dot (u t.1 t.2.1 t.2.2) v)‖
  have size (t : MomentTriple k) : ‖high t‖ ≤ normBound t := by
    obtain ⟨x,y,z⟩ := t
    by_cases vanish : Δ x y z = 0
    · simp [high,normBound,vanish]
    have outside : (x,y,z) ∉ binaryMomentMatches (binaryMomentRows b) := fun h ↦ vanish h.2.2.2.2.1
    have est := inverseMomentPhase_quadruple ψ nontriv A b c σ ρ p hs (Ring.two_ne_zero char) sym det hb x y z
    change ‖term (x,y,z)‖ ≤ normBound (x,y,z) +
      (if (x,y,z) ∈ binaryMomentMatches (binaryMomentRows b) then q^6 else 0) at est
    simpa only [high,normBound,term,inverseMomentQuartet,ite_eq_right vanish,ite_eq_right outside,
      add_zero] using est
  have bound : q^3*‖∑ t, high t‖ ≤ q^15 := by
    apply le_trans (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun t _ ↦ size t)) (pow_nonneg hq _))
    simpa only [Fintype.sum_prod_type,normBound,Δ,q] using gauss k ψ A nontriv char sym det u σ hs
  have splitTerm (t : MomentTriple k) : term t = high t + zero t := by
    dsimp only [high,zero,zeroInverseQuartet,term,Δ]
    split <;> simp_all
  have signed := fourthMoment_signedIdentity ψ nontriv g
  change _ = (Fintype.card k : ℂ)^3 * ∑ t, term t at signed
  simp_rw [splitTerm,Finset.sum_add_distrib] at signed
  have eq := congrArg norm signed
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),norm_mul,norm_pow,Complex.norm_natCast] at eq
  simp_rw [inverseSum_fourier]
  calc _ = q^3 * ‖(∑ t, high t) + ∑ t, zero t‖ := eq
       _ ≤ q^3 * (‖∑ t, high t‖ + ‖∑ t, zero t‖) := mul_le_mul_of_nonneg_left (norm_add_le ..) (pow_nonneg hq _)
       _ ≤ _ := by rw [mul_add]; exact add_le_add bound le_rfl

end DimensionGrowth
