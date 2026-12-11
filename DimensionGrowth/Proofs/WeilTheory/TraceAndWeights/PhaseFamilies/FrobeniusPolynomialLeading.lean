/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.FrobeniusQuadraticPhase
public import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm

/-! A polynomial criterion for the Frobenius sum. Projective smoothness
forces the coefficient matrix to be invertible. A quadratic perturbation
has a matrix presentation in all characteristics, including two. -/
public noncomputable section
open MvPolynomial Matrix
open scoped Classical Matrix
namespace DimensionGrowth
variable {k : Type} [Field k] {n : ℕ}

private theorem eval_linear_form (a x : Vec k n) : eval x (linForm a) = a ⬝ᵥ x := by
  simp [linForm,dotProduct]

private theorem quadratic_component_matrix (Q : Poly k n) (hom : Q.IsHomogeneous 2) :
    ∃ B : Mat k n, ∀ x, eval x Q = x ⬝ᵥ B *ᵥ x := by
  have member : Q ∈ (homogeneousSubmodule (Fin n) k 1) * (homogeneousSubmodule (Fin n) k 1) := by
    rw [←pow_two,homogeneousSubmodule_one_pow]
    exact hom
  apply Submodule.mul_induction_on (C := fun Q ↦ ∃ B : Mat k n, ∀ x, eval x Q = x ⬝ᵥ B *ᵥ x) member
  · intro P hp R hr
    obtain ⟨a,rfl⟩ := homogeneous_one hp
    obtain ⟨b,rfl⟩ := homogeneous_one hr
    refine ⟨vecMulVec a b,fun x ↦ ?_⟩
    rw [map_mul,eval_linear_form,eval_linear_form,vecMulVec_mulVec]
    change (∑ i, a i*x i) * (b ⬝ᵥ x) = ∑ i, x i * (a i * (b ⬝ᵥ x))
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro P R hp hr
    obtain ⟨A,ha⟩ := hp
    obtain ⟨B,hb⟩ := hr
    exact ⟨A+B,fun x ↦ by rw [map_add,ha,hb,add_mulVec,dotProduct_add]⟩

theorem quadraticPerturbation_matrix (R : Poly k n) (low : R.totalDegree ≤ 2) :
    ∃ (B : Mat k n) (v : Vec k n) (w : k), ∀ x,
      eval x R = x ⬝ᵥ B *ᵥ x + v ⬝ᵥ x + w := by
  have three : ∑ i ∈ Finset.range 3, homogeneousComponent i R = R := by
    refine Eq.trans (Finset.sum_subset (s₁ := Finset.range (R.totalDegree+1))
      (s₂ := Finset.range 3) (Finset.range_mono (by omega)) ?_).symm (sum_homogeneousComponent R)
    intro i _ hi
    exact homogeneousComponent_eq_zero i R (by simp only [Finset.mem_range] at hi; omega)
  obtain ⟨B,hB⟩ := quadratic_component_matrix _ (homogeneousComponent_mem 2 R)
  obtain ⟨v,hv⟩ := homogeneous_one (homogeneousComponent_mem 1 R)
  refine ⟨B,v,R.coeff 0,fun x ↦ ?_⟩
  have e := congrArg (eval x) three
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,homogeneousComponent_zero,
    hv,map_add,eval_C,eval_linear_form,hB] at e
  rw [←e]
  ring

@[expose] def frobeniusLeadingPolynomial (D : ℕ) (A : Mat k n) : Poly k n :=
  ∑ i, (X i)^D * linForm (A i)

theorem frobeniusLeadingPolynomial_homogeneous (D : ℕ) (A : Mat k n) :
    (frobeniusLeadingPolynomial D A).IsHomogeneous (D+1) := by
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.mul
  · simpa using (isHomogeneous_X k i).pow D
  · apply IsHomogeneous.sum
    intro j _
    simpa using (isHomogeneous_C (Fin n) (A i j)).mul (isHomogeneous_X k j)

theorem frobeniusLeadingPolynomial_eval (D : ℕ) (A : Mat k n) (x : Vec k n) :
    eval x (frobeniusLeadingPolynomial D A) = (fun i ↦ (x i)^D) ⬝ᵥ A *ᵥ x := by
  simp [frobeniusLeadingPolynomial,dotProduct,eval_linear_form,mulVec]

theorem frobeniusLeadingPolynomial_derivative (D : ℕ) (A : Mat k n) (zero : (D:k) = 0)
    (j : Fin n) (x : Vec k n) :
    eval x (pderiv j (frobeniusLeadingPolynomial D A)) = (Aᵀ *ᵥ (fun i ↦ (x i)^D)) j := by
  have z : (D : Poly k n) = 0 := by rw [←map_natCast (C : k →+* Poly k n),zero,map_zero]
  simp [frobeniusLeadingPolynomial,z,pderiv_linForm,mulVec,dotProduct,mul_comm]

/-- It suffices to know smoothness of the original leading form over the algebraic closure.
The Frobenius roots of a vector in the kernel already exist over the finite base field. -/
theorem frobeniusLeadingPolynomial_det [Fintype k] (F : Poly k n) (D : ℕ) (A : Mat k n)
    (σ : k ≃+* k) (power : ∀ x, σ x = x^D) (zero : (D:k) = 0)
    (top : homogeneousComponent F.totalDegree F = frobeniusLeadingPolynomial D A)
    (smooth : singularCone (atInfinity F) ⊆ {0}) : A.det ≠ 0 := by
  have inject : Function.Injective Aᵀ.mulVecLin := LinearMap.ker_eq_bot.mp ((LinearMap.ker_eq_bot').mpr (by
    intro t ht
    let y := σ.symm ∘ t
    have root : (fun i ↦ (y i)^D) = t := funext fun i ↦ (power _).symm.trans (σ.apply_symm_apply _)
    have eq : Aᵀ *ᵥ t = 0 := ht
    have val : eval y (frobeniusLeadingPolynomial D A) = 0 := by
      rw [frobeniusLeadingPolynomial_eval,root,←dotProduct_transpose_mulVec,dotProduct_comm,eq,zero_dotProduct]
    let φ := algebraMap k (Alg k)
    have geo (P : Poly k n) : eval (φ ∘ y) (geometric P) = φ (eval y P) := by
      rw [geometric,eval_map,eval₂_comp]
    have origin : φ ∘ y = 0 := smooth (show φ ∘ y ∈ singularCone (atInfinity F) by
      rw [atInfinity,top]
      refine ⟨by rw [geo,val,map_zero],fun i ↦ ?_⟩
      rw [geometric,pderiv_map]
      change eval (φ ∘ y) (geometric _) = 0
      rw [geo,frobeniusLeadingPolynomial_derivative D A zero,root,eq,Pi.zero_apply,map_zero])
    rw [←root]
    funext i
    have hy : y i = 0 := φ.injective (by simpa using congrFun origin i)
    rw [←power,hy,map_zero]
    rfl))
  have unit := (Matrix.isUnit_iff_isUnit_det Aᵀ).mp (Matrix.mulVec_injective_iff_isUnit.mp inject)
  simpa using unit.ne_zero

/-- The leading form is a Frobenius form of degree p^s+1 and all remaining
terms have degree at most two. For cubics in characteristic two the latter
condition follows from the cubic component alone. -/
@[expose] def HasFrobeniusQuadraticPresentation (F : Poly k n) : Prop :=
  ∃ (s : ℕ) (A : Mat k n) (R : Poly k n), 0 < s ∧
    F.totalDegree = (ringChar k)^s+1 ∧ R.totalDegree ≤ 2 ∧
    F = frobeniusLeadingPolynomial ((ringChar k)^s) A + R

theorem frobeniusPolynomial_smoothBound [Fintype k] (F : Poly k n) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    (rep : HasFrobeniusQuadraticPresentation F) (smooth : singularCone (atInfinity F) ⊆ {0}) :
    ‖phaseSum ψ Set.univ (fun x ↦ eval x F)‖ ≤
      ((F.totalDegree-1:ℕ):ℝ)^n * residueSize k^((n:ℝ)/2) := by
  obtain ⟨s,A,R,pos,deg,low,shape⟩ := rep
  let p := ringChar k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let D := p^s
  let σ := iterateFrobeniusEquiv k p s
  have power (x : k) : σ x = x^D := rfl
  have large : 1 < D := Nat.one_lt_pow pos.ne' (CharP.char_is_prime k p).one_lt
  have zero : (D:k) = 0 := by simp [D,zero_pow pos.ne']
  have top : homogeneousComponent F.totalDegree F = frobeniusLeadingPolynomial D A := by
    rw [deg,shape,map_add,homogeneousComponent_eq_self (frobeniusLeadingPolynomial_homogeneous _ _),
      homogeneousComponent_eq_zero _ _ (show R.totalDegree < D+1 by omega),add_zero]
  obtain ⟨B,v,w,quadratic⟩ := quadraticPerturbation_matrix R low
  have eq : (fun x ↦ eval x F) = frobeniusQuadraticPhase σ A B v w := by
    funext x
    rw [shape,map_add,frobeniusLeadingPolynomial_eval,quadratic]
    rw [frobeniusQuadraticPhase,show σ ∘ x = (fun i ↦ (x i)^D) from funext fun i ↦ power _]
    dsimp only [D,p]
    ring
  rw [eq,deg,Nat.add_sub_cancel]
  exact frobeniusQuadraticPhase_bound ψ nt σ D large power A B
    (frobeniusLeadingPolynomial_det F D A σ power zero top smooth) v w

end DimensionGrowth
