/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.BinaryMomentMatches
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import Mathlib.Analysis.Normed.Ring.Finite

/-! The six original frequencies in the regular-centre fourth moment.
The coefficient of their quadratic part is the signed reciprocal
difference. For zero coefficient the remaining linear character detects
exactly the binary tensor matching equations. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Matrix ComplexConjugate Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

def momentMask (ρ p : k) (x : Vec k 3) : Prop := x 0 * (x 0-ρ*p) * (x 0+(1-ρ)*p) ≠ 0

def inverseMomentPhase (A : Mat k 6) (b : Fin 6 → Poly k 2) (c : Poly k 3)
    (σ : k) (v : Vec k 6) (x : Vec k 3) : k :=
  σ*eval x c - quad A (σ • (fun i ↦ eval (momentTail x) (b i)) + v)/(σ*x 0)

def inverseMomentWeight (ψ : AddChar k ℂ) (A : Mat k 6) (b : Fin 6 → Poly k 2)
    (c : Poly k 3) (σ ρ p : k) (v : Vec k 6) (x : Vec k 3) : ℂ := by
  classical exact if momentMask ρ p x then ψ (inverseMomentPhase A b c σ v x) else 0

theorem inverseSum_fourier [Fintype k] (ψ : AddChar k ℂ) (A : Mat k 6) (b : Fin 6 → Poly k 2)
    (c : Poly k 3) (σ ρ p : k) (v : Vec k 6) (l : Vec k 3) :
    inverseSum ψ A b c σ ρ p v l = singleFT ψ (inverseMomentWeight ψ A b c σ ρ p v) l := by
  classical
  apply Finset.sum_congr rfl
  intro x _
  change (if momentMask ρ p x then
    ψ (σ*eval x c + dot l x - quad A (fun i ↦ σ*eval ![x 1,x 2] (b i)+v i)/(σ*x 0)) else 0) =
    inverseMomentWeight ψ A b c σ ρ p v x * ψ (dot l x)
  by_cases h : momentMask ρ p x
  · simp only [h,ite_true,inverseMomentWeight,← AddChar.map_add_eq_mul]
    apply congrArg ψ
    unfold inverseMomentPhase
    change _ = σ*eval x c - quad A (fun i ↦ σ*eval ![x 1,x 2] (b i)+v i)/(σ*x 0) + dot l x
    ring
  · simp only [h,ite_false,inverseMomentWeight,zero_mul]

def momentLinearFrequency (A : Mat k 6) (M : Matrix (Fin 6) (Fin 3) k) (x y z : Vec k 3) : Vec k 6 :=
  (-2:k) • A.mulVec (M.mulVec (momentTensorDifference x y z))

private theorem inverseMomentPhase_expand (A : Mat k 6) (b : Fin 6 → Poly k 2) (c : Poly k 3)
    (σ : k) (hs : σ ≠ 0) (sym : A.IsSymm) (hb : ∀ i, (b i).IsHomogeneous 2)
    (v : Vec k 6) (x : Vec k 3) :
    inverseMomentPhase A b c σ v x = inverseMomentPhase A b c σ 0 x -
      (x 0)⁻¹/σ * quad A v - 2 * dot (A.mulVec ((binaryMomentRows b).mulVec (inverseBinaryTensor x))) v := by
  let B : Vec k 6 := fun i ↦ eval (momentTail x) (b i)
  have val : (binaryMomentRows b).mulVec (binaryMomentValue (momentTail x)) = B :=
    funext fun i ↦ (binaryMomentRows_eval b hb _ i).symm
  have pair : dot (A.mulVec B) v = dot B (A.mulVec v) :=
    (dotProduct_comm (A.mulVec B) v).trans (sym.dotProduct_mulVec_comm (x := v) (y := B))
  simp only [inverseBinaryTensor,Matrix.mulVec_smul,val]
  change σ*eval x c - quad A (σ • B+v)/(σ*x 0) =
    σ*eval x c - quad A (σ • B+0)/(σ*x 0) - _ - 2 * (((x 0)⁻¹ • A.mulVec B) ⬝ᵥ v)
  rw [Pencil.quad_expand A sym B v,Pencil.quad_expand A sym B 0,smul_dotProduct,smul_eq_mul]
  change _ = _ - 2*((x 0)⁻¹ * dot (A.mulVec B) v)
  rw [pair]
  by_cases hx : x 0 = 0
  · simp [hx]
  · simp [quad,dot,Matrix.mulVec_zero]
    field_simp
    ring

theorem inverseMomentPhase_difference (A : Mat k 6) (b : Fin 6 → Poly k 2) (c : Poly k 3)
    (σ : k) (hs : σ ≠ 0) (sym : A.IsSymm) (hb : ∀ i, (b i).IsHomogeneous 2)
    (v : Vec k 6) (x y z : Vec k 3) :
    signedDifference (inverseMomentPhase A b c σ v) x y z =
      signedDifference (inverseMomentPhase A b c σ 0) x y z +
      (-signedDifference (fun t ↦ (t 0)⁻¹) x y z / σ * quad A v +
        dot (momentLinearFrequency A (binaryMomentRows b) x y z) v) := by
  let L (t : Vec k 3) := A.mulVec ((binaryMomentRows b).mulVec (inverseBinaryTensor t))
  have exp (t) := inverseMomentPhase_expand A b c σ hs sym hb v t
  unfold signedDifference
  rw [exp x,exp y,exp z,exp (x+y-z)]
  simp only [momentLinearFrequency,momentTensorDifference,Matrix.mulVec_add,Matrix.mulVec_sub]
  change _ = _ + (_ + ((-2:k) • (L x+L y-L z-L (x+y-z))) ⬝ᵥ v)
  rw [smul_dotProduct,smul_eq_mul,sub_dotProduct,sub_dotProduct,add_dotProduct]
  change _ = _ + (_ + (-2)*(dot (L x) v+dot (L y) v-dot (L z) v-dot (L (x+y-z)) v))
  dsimp only [L]
  ring

/-- The signed inner frequency sum, before taking absolute values or
summing the last normal coordinate in the square-output case. -/
theorem inverseMomentPhase_signedQuartet [Fintype k] (ψ : AddChar k ℂ)
    (A : Mat k 6) (b : Fin 6 → Poly k 2) (c : Poly k 3) (σ ρ p : k)
    (hs : σ ≠ 0) (sym : A.IsSymm) (hb : ∀ i, (b i).IsHomogeneous 2) (x y z : Vec k 3) :
    let g := inverseMomentWeight ψ A b c σ ρ p
    let Δ := signedDifference (fun t ↦ (t 0)⁻¹) x y z
    let u := momentLinearFrequency A (binaryMomentRows b) x y z
    (∑ v, (g v x * g v y) * conj (g v z * g v (x+y-z))) =
      if momentMask ρ p x ∧ momentMask ρ p y ∧ momentMask ρ p z ∧ momentMask ρ p (x+y-z) then
        ψ (signedDifference (inverseMomentPhase A b c σ 0) x y z) *
          phaseSum ψ Set.univ (fun v ↦ -Δ/σ * quad A v + dot u v)
      else 0 := by
  classical
  intro g Δ u
  by_cases keep : momentMask ρ p x ∧ momentMask ρ p y ∧ momentMask ρ p z ∧ momentMask ρ p (x+y-z)
  · rw [ite_eq_left keep]
    obtain ⟨hx,hy,hz,hd⟩ := keep
    let constant := signedDifference (inverseMomentPhase A b c σ 0) x y z
    have term (v : Vec k 6) :
        (g v x * g v y) * conj (g v z * g v (x+y-z)) =
        ψ constant * ψ (-Δ/σ * quad A v + dot u v) := by
      simp only [g,inverseMomentWeight,hx,hy,hz,hd,ite_true,← AddChar.map_add_eq_mul,
        AddChar.starComp_apply (CharP.char_is_prime k (ringChar k)).pos,AddChar.inv_apply]
      apply congrArg ψ
      have ident := inverseMomentPhase_difference A b c σ hs sym hb v x y z
      unfold signedDifference at ident
      change _ = signedDifference (inverseMomentPhase A b c σ 0) x y z + _
      dsimp only [Δ,u,signedDifference]
      linear_combination ident
    simp_rw [term,← Finset.mul_sum]
    simp [phaseSum,constant,Δ,u]
  · rw [ite_eq_right keep]
    have zero (v : Vec k 6) : (g v x * g v y) * conj (g v z * g v (x+y-z)) = 0 := by
      rcases not_and_or.mp keep with h | h
      · simp [g,inverseMomentWeight,h]
      rcases not_and_or.mp h with h | h
      · simp [g,inverseMomentWeight,h]
      rcases not_and_or.mp h with h | h <;> simp [g,inverseMomentWeight,h]
    simp only [zero,Finset.sum_const_zero]

theorem inverseMomentPhase_quadruple [Fintype k] (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1)
    (A : Mat k 6) (b : Fin 6 → Poly k 2) (c : Poly k 3) (σ ρ p : k)
    (hs : σ ≠ 0) (two : (2:k) ≠ 0) (sym : A.IsSymm) (det : A.det ≠ 0)
    (hb : ∀ i, (b i).IsHomogeneous 2) (x y z : Vec k 3) :
    let g := inverseMomentWeight ψ A b c σ ρ p
    let Δ := signedDifference (fun t ↦ (t 0)⁻¹) x y z
    let u := momentLinearFrequency A (binaryMomentRows b) x y z
    ‖∑ v, (g v x * g v y) * conj (g v z * g v (x+y-z))‖ ≤
      (if Δ = 0 then 0 else ‖phaseSum ψ Set.univ (fun v ↦ -Δ/σ * quad A v + dot u v)‖) +
      (if (x,y,z) ∈ binaryMomentMatches (binaryMomentRows b) then residueSize k^6 else 0) := by
  classical
  intro g Δ u
  have qpos : 0 ≤ residueSize k := by unfold residueSize; positivity
  have signed := inverseMomentPhase_signedQuartet ψ A b c σ ρ p hs sym hb x y z
  change (∑ v, (g v x * g v y) * conj (g v z * g v (x+y-z))) = _ at signed
  rw [signed]
  by_cases keep : momentMask ρ p x ∧ momentMask ρ p y ∧ momentMask ρ p z ∧ momentMask ρ p (x+y-z)
  · rw [ite_eq_left keep,norm_mul,AddChar.norm_apply,one_mul]
    change ‖phaseSum ψ Set.univ (fun v ↦ -Δ/σ * quad A v + dot u v)‖ ≤ _
    obtain ⟨hx,hy,hz,hd⟩ := keep
    by_cases inv : Δ = 0
    · simp only [phaseSum,Set.mem_univ,ite_true,inv,neg_zero,zero_div,zero_mul,zero_add,sum_char_dot ψ nontriv]
      by_cases freq : u = 0
      · have inj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
          ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr det))
        have eq : (binaryMomentRows b).mulVec (momentTensorDifference x y z) = 0 := by
          apply inj
          rw [Matrix.mulVec_zero]
          exact (smul_eq_zero.mp freq).resolve_left (neg_ne_zero.mpr two)
        have denom {t : Vec k 3} (h : momentMask ρ p t) : t 0 ≠ 0 :=
          left_ne_zero_of_mul (left_ne_zero_of_mul h)
        have matchpoint : (x,y,z) ∈ binaryMomentMatches (binaryMomentRows b) :=
          ⟨denom hx,denom hy,denom hz,denom hd,inv,eq⟩
        simp [freq,matchpoint,residueSize]
      · simp only [freq,ite_false,norm_zero]
        split <;> positivity
    · rw [ite_eq_right inv]
      apply le_add_of_nonneg_right
      split <;> positivity
  · rw [ite_eq_right keep,norm_zero]
    split <;> split <;> positivity

end DimensionGrowth
