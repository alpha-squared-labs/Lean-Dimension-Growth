/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldFibrePolars
import Mathlib.Algebra.Polynomial.Roots

/-! A nonvertex displacement in the three-heavy branch cuts out at
most two directions of the binary pencil in the affine slope chart. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def binaryQuadraticBasis (k : Type) [Field k] {n : ℕ} (i j : Fin n) (p : Fin 3) : Poly k n :=
  monomial (![quadraticMonomialIndex i i,quadraticMonomialIndex i j,quadraticMonomialIndex j j] p) 1

private theorem binaryBasis_eval (i j : Fin n) (y : Vec k n) (p : Fin 3) :
    eval y (binaryQuadraticBasis k i j p) = ![(y i)^2,y i*y j,(y j)^2] p := by
  have value (u v : Fin n) : eval y (monomial (quadraticMonomialIndex u v) (1:k)) = y u*y v := by
    have eq : monomial (quadraticMonomialIndex u v) (1:k) = X u * X v := by
      rw [X,X,monomial_mul_monomial,one_mul]
    rw [eq,map_mul,eval_X,eval_X]
  fin_cases p <;> simp [binaryQuadraticBasis,value,pow_two]

theorem binaryQuadratic_slopeDirections (i j : Fin n) {P : Poly k n}
    (mem : P ∈ Submodule.span k (Set.range (binaryQuadraticBasis k i j))) (nz : P ≠ 0) :
    ∃ D : Finset k, D.card ≤ 2 ∧
      ∀ y : Vec k n, y j ≠ 0 → eval y P = 0 → y i/y j ∈ D := by
  classical
  rw [← Fintype.range_linearCombination] at mem
  obtain ⟨a,eq⟩ := mem
  let Q : Polynomial k := Polynomial.C (a 0)*Polynomial.X^2+Polynomial.C (a 1)*Polynomial.X+Polynomial.C (a 2)
  have nonzero : Q ≠ 0 := by
    intro h
    have z (m : ℕ) := congrArg (fun q : Polynomial k ↦ q.coeff m) h
    have a₀ : a 0 = 0 := by simpa [Q,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using z 2
    have a₁ : a 1 = 0 := by simpa [Q,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using z 1
    have a₂ : a 2 = 0 := by simpa [Q,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow] using z 0
    apply nz
    rw [← eq,Fintype.linearCombination_apply,Fin.sum_univ_three,a₀,a₁,a₂,zero_smul,zero_smul,zero_smul,add_zero,add_zero]
  have deg : Q.natDegree ≤ 2 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply Polynomial.natDegree_add_le_of_degree_le
      · exact (Polynomial.natDegree_mul_le ..).trans (by simp)
      · exact (Polynomial.natDegree_mul_le ..).trans (by simp)
    · simp
  refine ⟨Q.roots.toFinset,(Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans deg),?_⟩
  intro y nonzeroY on
  rw [Multiset.mem_toFinset,Polynomial.mem_roots nonzero]
  change Q.eval (y i/y j) = 0
  rw [← eq,Fintype.linearCombination_apply,Fin.sum_univ_three] at on
  simp only [map_add,smul_eq_C_mul,map_mul,eval_C,binaryBasis_eval] at on
  change a 0*(y i)^2+a 1*(y i*y j)+a 2*(y j)^2 = 0 at on
  simp only [Q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]
  field_simp
  linear_combination on

def threeHeavyBinarySystem (G : Poly k 7) (σ : Equiv.Perm (Fin 7)) : Prop :=
  Submodule.span k (Set.range (fun i : Fin 3 ↦ pderiv (σ (Fin.natAdd 4 i)) G)) =
    Submodule.span k (Set.range (binaryQuadraticBasis k (σ 0) (σ 1)))

theorem threeHeavy_displacementDirections {G : Poly k 7} (rank : effective G = 7) (σ : Equiv.Perm (Fin 7))
    (binary : threeHeavyBinarySystem G σ) (h : Vec k 3) (nonzero : h ≠ 0) :
    let P := fibrePolarMap G (fun i : Fin 3 ↦ σ (Fin.natAdd 4 i)) h
    ∃ D : Finset k, D.card ≤ 2 ∧ ∀ y : Vec k 7, y (σ 1) ≠ 0 → eval y P = 0 → y (σ 0)/y (σ 1) ∈ D := by
  intro P
  let T := fibrePolarMap G (fun i : Fin 3 ↦ σ (Fin.natAdd 4 i))
  have inject : Function.Injective T := fibrePolarMap_injective rank (σ.injective.comp (Fin.natAdd_injective 3 4))
  have mem : P ∈ LinearMap.range T := ⟨h,rfl⟩
  have range : LinearMap.range T = Submodule.span k (Set.range (binaryQuadraticBasis k (σ 0) (σ 1))) :=
    (Fintype.range_linearCombination ..).trans binary
  exact binaryQuadratic_slopeDirections _ _ (range.le mem) (fun z ↦ nonzero (inject (z.trans T.map_zero.symm)))

end DimensionGrowth
