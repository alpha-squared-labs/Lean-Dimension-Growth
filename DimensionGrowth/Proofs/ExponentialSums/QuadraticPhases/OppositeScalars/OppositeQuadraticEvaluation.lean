/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicPhase
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticGaussScaling
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointCrossRank

/-! Exact opposite-scalar evaluation with the original Q⁻². The
exceptional full scalar sum requires both phase levels to vanish and
even Hessian rank; a frequency outside the image vanishes identically. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] [DecidableEq k] {n : ℕ}

omit [Fintype k] [DecidableEq k] in
private theorem quad_translate (A : Mat k n) (sym : A.IsSymm) (x u : Vec k n) (c : k) :
    quad A (x+c • u)=quad A x+2*c*dot (A *ᵥ u) x+c^2*quad A u := by
  change (x+c • u) ⬝ᵥ A *ᵥ (x+c • u)=x ⬝ᵥ A *ᵥ x+2*c*((A *ᵥ u) ⬝ᵥ x)+c^2*(u ⬝ᵥ A *ᵥ u)
  rw [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_add,dotProduct_smul,dotProduct_smul,
    sym.dotProduct_mulVec_comm (x:=u) (y:=x),dotProduct_comm (A *ᵥ u) x]
  simp only [smul_eq_mul]
  ring

theorem oppositeQuadratic_offImage (ψ : AddChar k ℂ) (nontriv : ψ≠1) (odd : ringChar k≠2)
    (A : Mat k n) (sym : A.IsSymm) (a : k) (v : Vec k n) (outside : v∉A.mulVecLin.range) : oppositeQuadraticPiece ψ A a v=0 := by
  classical
  have fails : ¬ ∀ w, A *ᵥ w=0 → dot v w=0 := fun kill ↦ outside ((endpointQuadratic_compatibility_iff A sym v).mp kill)
  push Not at fails
  obtain ⟨w,kw,nw⟩ := fails
  unfold oppositeQuadraticPiece
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro r _
  split_ifs with nr
  · rfl
  have off := (quadratic_rank_radical ψ nontriv odd (r • A) (sym.smul r) v).2
    ⟨w,by rw [smul_mulVec,kw,smul_zero],nw⟩
  have q (x : Vec k n) : quad (r • A) x=r*quad A x := by
    change x ⬝ᵥ (r • A) *ᵥ x=_
    rw [smul_mulVec,dotProduct_smul]; rfl
  have eq : phaseSum ψ Set.univ (fun x ↦ r*(quad A x+a)+dot v x)=
      ψ (r*a)*phaseSum ψ Set.univ (fun x ↦ quad (r • A) x+dot v x) := by
    unfold phaseSum
    simp only [Set.mem_univ,ite_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [←AddChar.map_add_eq_mul,q]; congr 1; ring
  rw [eq,off,mul_zero]

/-- For v=A u the reciprocal coefficient is -q(u)/4. This value is
unchanged if u is translated by a radical vector. -/
theorem oppositeQuadratic_scalarFormula (ψ : AddChar k ℂ) (nontriv : ψ≠1) (odd : ringChar k≠2)
    (A : Mat k n) (sym : A.IsSymm) (a : k) (u : Vec k n) :
    oppositeQuadraticPiece ψ A a (A *ᵥ u) = (Fintype.card k:ℂ)⁻¹^2 * (∑ x,ψ (quad A x)) *
      ∑ r : k, if r=0 then 0 else (quadraticChar k r:ℂ)^A.rank*ψ (a*r+(-quad A u/4)/r) := by
  classical
  unfold oppositeQuadraticPiece
  rw [mul_assoc]
  apply congrArg (fun z : ℂ ↦ (Fintype.card k:ℂ)⁻¹^2*z)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases nr : r=0
  · simp [nr]
  simp only [nr,ite_false]
  let c : k := (2*r)⁻¹
  let d := a*r+(-quad A u/4)/r
  have term (x : Vec k n) : r*(quad A x+a)+dot (A *ᵥ u) x=d+r*quad A (x+c • u) := by
    rw [quad_translate A sym]
    dsimp only [d,c]
    rw [show (4:k)=2*2 by ring]
    field_simp [nr,Ring.two_ne_zero odd]
    ring
  calc
    _ = ψ d * ∑ x : Vec k n,ψ (r*quad A (x+c • u)) := by
      simp only [phaseSum,Set.mem_univ,ite_true,term,AddChar.map_add_eq_mul,Finset.mul_sum]
    _ = ψ d * ∑ x : Vec k n,ψ (r*quad A x) := congrArg (ψ d*·)
      (Equiv.sum_comp (Equiv.addRight (c • u)) (fun x : Vec k n ↦ ψ (r*quad A x)))
    _ = _ := by rw [quadraticGauss_rankScaling ψ nontriv odd A sym r nr]; dsimp only [d]; ring


/-- The compatible opposite piece splits into the norm of a quadratic
Gauss sum and a one-variable scalar sum, including both parity cases. -/
theorem oppositeQuadratic_normFormula (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (odd : ringChar k≠2) (A : Mat k n) (sym : A.IsSymm) (a : k) (u : Vec k n) :
    let q := residueSize k
    let d := -quad A u/4
    ‖oppositeQuadraticPiece ψ A a (A *ᵥ u)‖=q^((n:ℝ)-A.rank/2-2)*
      ‖∑ r : k, if r=0 then (0:ℂ) else (quadraticChar k r:ℂ)^A.rank * ψ (a*r+d/r)‖ := by
  classical
  intro q d
  have qp : 0<q := by dsimp [q,residueSize]; positivity
  have G := (quadratic_rank_radical ψ nontriv odd A sym 0).1 (fun _ _ ↦ by simp [dot])
  have size : ‖∑ x : Vec k n,ψ (quad A x)‖=q^((n:ℝ)-A.rank/2) := by
    simpa [phaseSum,dot,q] using G
  rw [oppositeQuadratic_scalarFormula ψ nontriv odd A sym,norm_mul,norm_mul,norm_pow,norm_inv,Complex.norm_natCast,size]
  rw [Real.rpow_sub qp ((n:ℝ)-A.rank/2) 2,Real.rpow_two,inv_pow]
  change (q^2)⁻¹*q^((n:ℝ)-A.rank/2)*_=(_/q^2)*_
  ring

theorem oppositeQuadratic_bounds (gauss : Claim.quadraticAndScalarSums) (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (odd : ringChar k≠2) (A : Mat k n) (sym : A.IsSymm) (a : k) (u : Vec k n) :
    let q := residueSize k
    let T := oppositeQuadraticPiece ψ A a (A *ᵥ u)
    (a≠0 ∨ quad A u≠0 ∨ Odd A.rank → ‖T‖ ≤ 2*q^((n:ℝ)-A.rank/2-3/2)) ∧
    (a=0 → quad A u=0 → Even A.rank → ‖T‖ = q^((n:ℝ)-A.rank/2-2)*(q-1)) := by
  classical
  intro q T
  have qp : 0<q := by dsimp [q,residueSize]; positivity
  have one : 1 ≤ q := by dsimp [q,residueSize]; exact_mod_cast Fintype.card_pos (α:=k)
  let d := -quad A u/4
  let S := ∑ r : k, if r=0 then (0:ℂ) else (quadraticChar k r:ℂ)^A.rank * ψ (a*r+d/r)
  have eq : ‖T‖=q^((n:ℝ)-A.rank/2-2)*‖S‖ := oppositeQuadratic_normFormula ψ nontriv odd A sym a u
  obtain ⟨scalar,full⟩ := (gauss k ψ nontriv odd).2 a d A.rank
  constructor
  · intro test
    have nd : quad A u≠0 → d≠0 := fun nz ↦ div_ne_zero (neg_ne_zero.mpr nz) (by rw [show (4:k)=2*2 by ring]; exact mul_ne_zero (Ring.two_ne_zero odd) (Ring.two_ne_zero odd))
    have bound : ‖S‖ ≤ 2*Real.sqrt q := scalar (test.imp_right (Or.imp_left nd))
    rw [eq]
    calc
      _ ≤ q^((n:ℝ)-A.rank/2-2)*(2*Real.sqrt q) := mul_le_mul_of_nonneg_left bound (Real.rpow_nonneg qp.le _)
      _ = _ := by rw [Real.sqrt_eq_rpow,show (n:ℝ)-A.rank/2-3/2=((n:ℝ)-A.rank/2-2)+1/2 by ring,Real.rpow_add qp]; ring
  · intro na zero even
    have z : d=0 := by simp [d,zero]
    have scalarEq : S=(Fintype.card k:ℂ)-1 := full na z even
    rw [eq,scalarEq]
    congr 1
    change ‖((Fintype.card k:ℝ):ℂ)-((1:ℝ):ℂ)‖=q-1
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (by exact sub_nonneg.mpr one)]
    rfl

end DimensionGrowth
