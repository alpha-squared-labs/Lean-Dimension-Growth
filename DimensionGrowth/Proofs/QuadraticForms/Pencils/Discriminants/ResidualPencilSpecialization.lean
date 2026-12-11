/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.ResidualQuadricPencil
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Funext

/-! The normal derivative of a cubic in pencil coordinates z=t*y.
The factor y is cancelled in the polynomial ring before any choice of the
point, so the conclusion also holds on the base plane y=z=0. -/

@[expose] public noncomputable section
open Matrix Polynomial
open scoped Polynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Substitute z=t*Xⱼ, retaining all n vector coordinates as coefficients. -/
def pencilRestriction (j : Fin n) : Poly k (n+1) →+* (Poly k n)[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Fin.snoc (fun i : Fin n ↦ Polynomial.C (MvPolynomial.X i)) (Polynomial.X * Polynomial.C (MvPolynomial.X j)))

def residualMatrixFamily (M : Matrix (Fin n) (Fin n) k[X]) : (Poly k n)[X] :=
  let x (i : Fin n) := Polynomial.C (MvPolynomial.X i : Poly k n)
  x ⬝ᵥ ((M.map (Polynomial.mapRingHom (MvPolynomial.C : k →+* Poly k n))) *ᵥ x)

private theorem pencilRestriction_derivative (j : Fin n) (F : Poly k (n+1)) :
    (pencilRestriction j F).derivative = Polynomial.C (MvPolynomial.X j) *
      pencilRestriction j (MvPolynomial.pderiv (Fin.last n) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [pencilRestriction]
  | add p q hp hq => rw [map_add,map_add,hp,hq,← mul_add,map_add,map_add]
  | mul_X p i ih =>
    dsimp only [pencilRestriction] at ih
    cases i using Fin.lastCases with
    | last =>
      simp only [map_mul,derivative_mul,ih,pencilRestriction,MvPolynomial.eval₂Hom_X',Fin.snoc_last,
        derivative_X,derivative_C,one_mul,mul_zero,add_zero,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X_self,
        mul_one,map_add]
      ring
    | cast i =>
      simp only [map_mul,derivative_mul,ih,pencilRestriction,MvPolynomial.eval₂Hom_X',Fin.snoc_castSucc,
        derivative_C,mul_zero,add_zero,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_X_of_ne (Fin.castSucc_ne_last i)]
      ring

private theorem pencilRestriction_eval (j : Fin n) (v : Vec k n) (t : k) (F : Poly k (n+1)) :
    ((pencilRestriction j F).map (MvPolynomial.eval v)).eval t = MvPolynomial.eval (Fin.snoc v (t*v j)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [pencilRestriction]
  | add p q hp hq => simp only [map_add,Polynomial.map_add,eval_add,hp,hq]
  | mul_X p i ih =>
    rw [map_mul,Polynomial.map_mul,eval_mul,ih,map_mul]
    congr 1
    cases i using Fin.lastCases <;> simp [pencilRestriction]
    exact mul_comm ..

private theorem residualMatrixFamily_eval (M : Matrix (Fin n) (Fin n) k[X]) (v : Vec k n) :
    (residualMatrixFamily M).map (MvPolynomial.eval v) =
      (Polynomial.C ∘ v) ⬝ᵥ (M *ᵥ (Polynomial.C ∘ v)) := by
  let atV := Polynomial.mapRingHom (MvPolynomial.eval v)
  let lift := Polynomial.mapRingHom (MvPolynomial.C : k →+* Poly k n)
  let x (i : Fin n) := Polynomial.C (MvPolynomial.X i : Poly k n)
  have coords : atV ∘ x = Polynomial.C ∘ v := funext fun i ↦ by simp [atV,x]
  have matrix : (M.map lift).map atV = M := by
    apply Matrix.ext
    intro i j
    change Polynomial.map (MvPolynomial.eval v) ((M i j).map MvPolynomial.C) = M i j
    rw [Polynomial.map_map,show (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id k by ext; simp,
      Polynomial.map_id]
  change atV (x ⬝ᵥ (M.map lift *ᵥ x)) = _
  rw [atV.map_dotProduct,coords,show atV ∘ (M.map lift *ᵥ x) = (M.map lift).map atV *ᵥ (atV ∘ x) from
    funext (atV.map_mulVec _ _),coords,matrix]

private theorem residualMember_eval (j : Fin n) (M : Matrix (Fin n) (Fin n) k[X])
    (t : k) (v : Vec k n) :
    (((Polynomial.C (MvPolynomial.X j) * residualMatrixFamily M).map (MvPolynomial.eval v)).eval t) =
      v j * (v ⬝ᵥ ((M.map (evalRingHom t)) *ᵥ v)) := by
  rw [Polynomial.map_mul,eval_mul,Polynomial.map_C,
    MvPolynomial.eval_X,eval_C,residualMatrixFamily_eval]
  let ev := evalRingHom t
  have coords : ev ∘ (Polynomial.C ∘ v) = v := funext fun _ ↦ eval_C
  congr 1
  change ev (_ ⬝ᵥ _) = _
  rw [ev.map_dotProduct,coords,show ev ∘ (M *ᵥ (Polynomial.C ∘ v)) = M.map ev *ᵥ (ev ∘ (Polynomial.C ∘ v))
    from funext (ev.map_mulVec _ _),coords]

/-- The residual matrix gives the member equation at every vector, including
on the base of the pencil. -/
theorem residualPencil_memberValue (j : Fin n) (F : Poly k (n+1)) (M : Matrix (Fin n) (Fin n) k[X])
    (factor : pencilRestriction j F = Polynomial.C (MvPolynomial.X j) * residualMatrixFamily M)
    (t : k) (v : Vec k n) :
    MvPolynomial.eval (Fin.snoc v (t*v j)) F = v j * (v ⬝ᵥ ((M.map (evalRingHom t)) *ᵥ v)) := by
  rw [← pencilRestriction_eval j v t,factor,residualMember_eval]

/-- Over an infinite field, evaluation at all parameters and all vectors gives
the polynomial identity needed before cancellation on the pencil base. -/
theorem pencilRestriction_of_memberValues [Infinite k] (j : Fin n) (F : Poly k (n+1))
    (M : Matrix (Fin n) (Fin n) k[X]) (values : ∀ (t : k) (v : Vec k n),
      MvPolynomial.eval (Fin.snoc v (t*v j)) F = v j * (v ⬝ᵥ ((M.map (evalRingHom t)) *ᵥ v))) :
    pencilRestriction j F = Polynomial.C (MvPolynomial.X j) * residualMatrixFamily M := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  apply MvPolynomial.funext
  intro v
  have equal := Polynomial.funext (fun t ↦ (pencilRestriction_eval j v t F).trans
    ((values t v).trans (residualMember_eval j M t v).symm))
  simpa only [Polynomial.coeff_map] using congrArg (fun P : k[X] ↦ P.coeff i) equal

/-- Differentiation in t and cancellation in k[X₁,…,Xₙ][t] recover the omitted
ambient partial derivative at every vector of the pencil member. -/
theorem residualPencil_normalDerivative (j : Fin n) (F : Poly k (n+1)) (M : Matrix (Fin n) (Fin n) k[X])
    (factor : pencilRestriction j F = Polynomial.C (MvPolynomial.X j) * residualMatrixFamily M)
    (t : k) (v : Vec k n) :
    MvPolynomial.eval (Fin.snoc v (t*v j)) (MvPolynomial.pderiv (Fin.last n) F) =
      (((Polynomial.C ∘ v) ⬝ᵥ (M *ᵥ (Polynomial.C ∘ v))).derivative).eval t := by
  have deriv := congrArg derivative factor
  rw [pencilRestriction_derivative,derivative_mul,derivative_C,zero_mul,zero_add] at deriv
  have unitFactor : (Polynomial.C (MvPolynomial.X j : Poly k n)) ≠ 0 := Polynomial.C_ne_zero.mpr (MvPolynomial.X_ne_zero j)
  have eq := mul_left_cancel₀ unitFactor deriv
  rw [← pencilRestriction_eval j v t,eq,← Polynomial.derivative_map,residualMatrixFamily_eval]

/-- For any normalized residual pencil with a symmetric n-by-n matrix of
degree at most h, at most n*h finite parameters can support a radical vector
where the omitted normal derivative of the cubic is nonzero. -/
theorem residualPencil_regularWitness (j : Fin n) (F : Poly k (n+1)) (M : Matrix (Fin n) (Fin n) k[X])
    (sym : M.IsSymm) {h : ℕ} (degree : ∀ i j, (M i j).natDegree ≤ h)
    (factor : pencilRestriction j F = Polynomial.C (MvPolynomial.X j) * residualMatrixFamily M) :
    ∃ bad : Finset k, bad.card ≤ n*h ∧ ∀ t ∉ bad, ∀ v : Vec k n,
      MvPolynomial.eval (Fin.snoc v (t*v j)) (MvPolynomial.pderiv (Fin.last n) F) ≠ 0 →
      M.map (evalRingHom t) *ᵥ v ≠ 0 := by
  classical
  obtain ⟨D,nz,deg,van⟩ := pencilRadical_derivative M degree
  refine ⟨D.roots.toFinset,(Multiset.toFinset_card_le _).trans (D.card_roots'.trans deg),?_⟩
  intro t outside v normal radical
  have nonzero : D.eval t ≠ 0 := fun eq ↦ outside (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr eq))
  have left : v ᵥ* M.map (evalRingHom t) = 0 := by
    conv_lhs => rw [← (sym.map (evalRingHom t)).eq,Matrix.vecMul_transpose]
    exact radical
  exact normal ((residualPencil_normalDerivative j F M factor t v).trans (van t nonzero v v left radical))

end DimensionGrowth
