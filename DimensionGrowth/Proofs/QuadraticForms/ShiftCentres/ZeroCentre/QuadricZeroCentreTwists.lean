/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The three independent normal twists and the affine span of the
nonzero binary level at the zero centre in the quadric-span count in effective rank at least ten. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem splitNormalDot (v p : Vec k 3) : dot v p = v 0*p 0+dot (Fin.tail v) (Fin.tail p) :=
  Fin.sum_univ_succ _

/-- In the original residue field, the normal frequency has the two
binary coefficients and the independent coefficient of the scalar ratio.
The inverse recovers the first normal coefficient using the actual p_y. -/
def quadricZeroCentreTwistEquiv (p : Vec k 3) (hp : p 0 ≠ 0) :
    Vec k 3 ≃ₗ[k] (Vec k 2 × k) where
  toFun l := (Fin.tail l,-dot l p)
  invFun w := Fin.cons ((-w.2-dot w.1 (Fin.tail p))/p 0) w.1
  left_inv l := by
    change Fin.cons ((- -dot l p-dot (Fin.tail l) (Fin.tail p))/p 0) (Fin.tail l) = l
    rw [neg_neg,splitNormalDot,add_sub_cancel_right,mul_div_cancel_right₀ _ hp,Fin.cons_self_tail]
  right_inv w := by
    rcases w with ⟨z,r⟩
    apply Prod.ext
    · change Fin.tail (Fin.cons (α := fun _ : Fin 3 ↦ k) ((-r-dot z (Fin.tail p))/p 0) z) = z
      exact Fin.tail_cons _ _
    · change -dot (Fin.cons ((-r-dot z (Fin.tail p))/p 0) z) p = r
      rw [splitNormalDot,Fin.cons_zero,Fin.tail_cons,div_mul_cancel₀ _ hp,sub_add_cancel,neg_neg]
  map_add' l v := Prod.ext rfl (show -((l+v) ⬝ᵥ p) = -(l ⬝ᵥ p)+ -(v ⬝ᵥ p) by rw [add_dotProduct,neg_add])
  map_smul' r l := Prod.ext rfl (show -((r • l) ⬝ᵥ p) = r • -(l ⬝ᵥ p) by rw [smul_dotProduct,smul_neg])

theorem quadricZeroCentreTwist_phase (p : Vec k 3) (hp : p 0 ≠ 0) (l : Vec k 3) (z : Vec k 2) (ρ : k) :
    let w := quadricZeroCentreTwistEquiv p hp l
    dot l (Fin.cons 0 z) - ρ*dot l p = dot w.1 z + w.2*ρ := by
  intro w
  change dot l (Fin.cons 0 z) - ρ*dot l p = dot (Fin.tail l) z + (-dot l p)*ρ
  rw [splitNormalDot l (Fin.cons 0 z),Fin.cons_zero,Fin.tail_cons,mul_zero,zero_add]
  ring

def quadricZeroCentreSurface (b : Poly k 2) (μ : k) : Set (Vec k 2 × k) :=
  {w | w.2 ≠ 0 ∧ w.2 ≠ 1 ∧ eval w.1 b=μ*w.2*(1-w.2)}

/-- Over the algebraic closure of an odd-characteristic residue field
the whole open level detects every nonzero linear twist. At a fixed ratio
the opposite points isolate both binary coefficients. Varying the ratio
then detects the last coefficient. -/
theorem quadricZeroCentre_noConstantTwist [IsAlgClosed k] [NeZero (2:k)]
    (b : Poly k 2) (quad : b.IsHomogeneous 2) (nb : b ≠ 0) (μ : k) (unit : μ ≠ 0)
    (L : Dual k (Vec k 2 × k))
    (constant : ∀ x ∈ quadricZeroCentreSurface b μ, ∀ y ∈ quadricZeroCentreSurface b μ, L x = L y) : L=0 := by
  classical
  obtain ⟨ρ,hr⟩ := Infinite.exists_notMem_finset ({0,1} : Finset k)
  obtain ⟨r0,r1⟩ : ρ ≠ 0 ∧ ρ ≠ 1 := by simpa using hr
  have lift (z : Vec k 2) (hit : eval z b ≠ 0) (r : k) (n0 : r ≠ 0) (n1 : r ≠ 1) :
      ∃ c : k, c ≠ 0 ∧ (c • z,r) ∈ quadricZeroCentreSurface b μ ∧ ((-c) • z,r) ∈ quadricZeroCentreSurface b μ := by
    let v := μ*r*(1-r)
    have nv : v ≠ 0 := mul_ne_zero (mul_ne_zero unit n0) (sub_ne_zero.mpr n1.symm)
    obtain ⟨c,eq⟩ := IsAlgClosed.exists_pow_nat_eq (v/eval z b) (by decide : 0 < 2)
    have nz : c ≠ 0 := by rintro rfl; exact (div_ne_zero nv hit) (by simpa using eq.symm)
    refine ⟨c,nz,⟨n0,n1,?_⟩,⟨n0,n1,?_⟩⟩
    · rw [quad.eval_smul,eq,div_mul_cancel₀ _ hit]
    · rw [quad.eval_smul,neg_sq,eq,div_mul_cancel₀ _ hit]
  let D := L.comp (LinearMap.inl k (Vec k 2) k)
  have split (z : Vec k 2) (r : k) : L (z,r) = D z + r*L (0,1) := by
    have points : (z,r) = (z,0)+r • ((0,1) : Vec k 2 × k) := by simp
    rw [points,map_add,map_smul,smul_eq_mul]; rfl
  have onNonzero (z : Vec k 2) (hit : eval z b ≠ 0) : D z=0 := by
    obtain ⟨c,nc,yes,neg⟩ := lift z hit ρ r0 r1
    have eq := constant _ yes _ neg
    rw [split (c • z) ρ,split ((-c) • z) ρ,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at eq
    have vanish : 2*c*D z=0 := by linear_combination eq
    exact (mul_eq_zero.mp vanish).resolve_left (mul_ne_zero (NeZero.ne _) nc)
  let P := functionalPolynomial D
  have prodZero : b*P=0 := MvPolynomial.funext fun z ↦ by
    rw [map_mul,map_zero,show eval z P=D z from eval_functionalPolynomial ..]
    by_cases zero : eval z b=0
    · rw [zero,zero_mul]
    · rw [onNonzero z zero,mul_zero]
  have dz (z : Vec k 2) : D z=0 := by
    rw [← show eval z P = D z from eval_functionalPolynomial ..,(mul_eq_zero.mp prodZero).resolve_left nb,map_zero]
  obtain ⟨z,hit⟩ : ∃ z, eval z b≠0 := by
    by_contra! all
    exact nb (MvPolynomial.funext fun x ↦ (all x).trans (map_zero _).symm)
  obtain ⟨τ,ht⟩ := Infinite.exists_notMem_finset ({0,1,ρ} : Finset k)
  obtain ⟨t0,t1,tr⟩ : τ ≠ 0 ∧ τ ≠ 1 ∧ τ ≠ ρ := by simpa using ht
  obtain ⟨u,_,atρ,_⟩ := lift z hit ρ r0 r1
  obtain ⟨v,_,atτ,_⟩ := lift z hit τ t0 t1
  have eq := constant _ atτ _ atρ
  rw [split (v • z) τ,split (u • z) ρ,dz,dz,zero_add,zero_add] at eq
  have vanish : (τ-ρ)*L (0,1) = 0 := by rw [sub_mul,eq,sub_self]
  have last := (mul_eq_zero.mp vanish).resolve_left (sub_ne_zero.mpr tr)
  apply LinearMap.ext
  rintro ⟨x,r⟩
  rw [split,dz,last,mul_zero,zero_add,LinearMap.zero_apply]

theorem quadricZeroCentre_affineSpan [IsAlgClosed k] [NeZero (2:k)]
    (b : Poly k 2) (quad : b.IsHomogeneous 2) (nb : b ≠ 0) (μ : k) (unit : μ ≠ 0) :
    affineSpan k (quadricZeroCentreSurface b μ) = ⊤ := by
  let X := quadricZeroCentreSurface b μ
  apply (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial k (Vec k 2 × k) (Vec k 2 × k)).mpr
  by_contra smaller
  obtain ⟨L,ne,ann⟩ := (vectorSpan k X).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr smaller)
  apply ne
  apply quadricZeroCentre_noConstantTwist b quad nb μ unit
  intro x hx y hy
  have zero : L (x-y)=0 := ann (vsub_mem_vectorSpan k hx hy)
  exact sub_eq_zero.mp ((map_sub L x y).symm.trans zero)

end DimensionGrowth
