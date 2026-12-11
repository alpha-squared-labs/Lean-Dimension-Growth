/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScaleCurve
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilOddScaleChart
import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerTwistSums
import Mathlib.Tactic

/-! The odd-rank scale character against a cubic, linear and reciprocal
phase. Both the torus and its square cover are original-field curves. -/
public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.RegularPencil
set_option autoImplicit false
set_option quotPrecheck false
variable {k : Type} [Field k]

/-- The two possible torus parametrizations give the same square-root
bound for the cubic-linear-reciprocal phase, provided it varies. -/
private theorem torusScale_bound : ∃ (C : ℝ) (p₀ : ℕ), 0<C ∧
    ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k → ∀ (ψ : AddChar k ℂ), ψ≠1 →
    ∀ (c a d : k) (j : ℕ), (j=1 ∨ j=2) → (c≠0 ∨ a≠0 ∨ d≠0) →
    ‖∑ x : k, if x=0 then 0 else ψ (c*x^(3*j)+a*x^j+d/x^j)‖ ≤ C*Real.sqrt (residueSize k) := by
  obtain ⟨C,p,pos,bound⟩ := planeCurveFinitePhase_bound 5 6
  refine ⟨C,p,pos,?_⟩
  intro k _ _ high ψ nt c a d j small live
  rw [←scaleTrace]
  have one : j≤2 := by omega
  have deg (u : k) (i : Fin 2) (w : ℕ) (le : w≤6) : (MvPolynomial.C u*X i^w).totalDegree ≤ 6 :=
    (totalDegree_mul ..).trans (by simpa using (le_trans (totalDegree_pow (X i : Poly k 2) w) (by simpa using le)))
  have stable (σ : Alg k ≃ₐ[k] Alg k) (x : Vec (Alg k) 2) :
      extendVec σ.toRingHom x ∈ torus (Alg k) ↔ x∈torus (Alg k) := by
    change σ (x 0)*σ (x 1)=1 ↔ _
    rw [←map_mul,←map_one σ]
    exact σ.injective.eq_iff
  exact bound k high _ _ (torusGeometry (Alg k)).1 ((totalDegree_add ..).trans (max_le
    ((totalDegree_add ..).trans (max_le (deg c 0 (3*j) (by omega)) (deg a 0 j (by omega)))) (deg d 1 j (by omega))))
    (polynomialPhase_definedOver _ _ stable) (torusGeometry (Alg k)).2 (scaleFibres c a d j small live) ψ nt

/-- On the entire punctured original-field scale line the quadratic
character gives square-root cancellation for every cubic, linear and
reciprocal coefficient, including three zero coefficients. -/
theorem oddScaleWeil : ∃ (C : ℝ) (p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k],
    p₀<ringChar k → ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ c a d : k,
    ‖∑ x : k, (quadraticChar k x:ℂ)*ψ (c*x^3+a*x+d/x)‖≤C*Real.sqrt (residueSize k) := by
  obtain ⟨C,p,pos,bound⟩ := torusScale_bound
  refine ⟨2*C,max p 2,by positivity,?_⟩
  intro k _ _ high ψ nt c a d
  have odd : ringChar k≠2 := by omega
  let f (x : k) : ℂ := if x=0 then 0 else ψ (c*x^3+a*x+d/x)
  have sq : (∑ x : k, f (x^2))=∑ x : k, ((quadraticChar k x:ℂ)+1)*f x := by
    calc
      _ = ∑ y : k, ∑ x : k, if x^2=y then f y else 0 := by rw [sum_comm]; simp
      _ = _ := by
        apply sum_congr rfl
        intro y _
        have h : ((univ.filter (fun x : k ↦ x^2=y)).card : ℤ)=quadraticChar k y+1 := by
          simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts odd y
        rw [←sum_filter,sum_const,nsmul_eq_mul]
        exact congrArg (·*f y) (by exact_mod_cast h)
  have id : (∑ x : k,(quadraticChar k x:ℂ)*ψ (c*x^3+a*x+d/x))=
      (∑ x : k,f (x^2))-(∑ x : k,f x) := by
    rw [sq,←sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases z : x=0 <;> simp [f,z,add_mul]
  by_cases live : c≠0 ∨ a≠0 ∨ d≠0
  · rw [id]
    have high' := (le_max_left p 2).trans_lt high
    have more := bound k high' ψ nt c a d 2 (Or.inr rfl) live
    have less := bound k high' ψ nt c a d 1 (Or.inl rfl) live
    have equal (x : k) : f (x^2)=(if x=0 then 0 else ψ (c*x^(3*2)+a*x^2+d/x^2)) := by
      simp [f,←pow_mul]
    simp_rw [equal]
    apply (norm_sub_le ..).trans
    exact (add_le_add more (by simpa [f] using less)).trans_eq (by ring)
  · push Not at live
    rcases live with ⟨rfl,rfl,rfl⟩
    have h : (∑ x : k,(quadraticChar k x:ℂ))=0 := by exact_mod_cast quadraticChar_sum_zero odd
    simp only [zero_mul,zero_div,zero_add,AddChar.map_zero_eq_one,mul_one,h,norm_zero]
    positivity

end DimensionGrowth.RegularPencil
