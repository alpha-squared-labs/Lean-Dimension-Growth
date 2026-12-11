/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollMinorIdeals
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeRationalCoordinate
import all DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.CubicScrollBlocks
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! Recognition in the opposite direction to the chart computation:
the adjacent minors of a block frame cut out exactly the parametrized
scroll on points. Its irreducibility and dimension then identify a
closed subcone of the expected dimension with the whole scroll. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
namespace ScrollBlocks

variable {k : Type} [Field k] {r n : ℕ} (a : Fin r → ℕ)
  (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k))

/-- The rank-one equations recover a common base parameter even on the
chart where all upper entries vanish, and allow zero-degree blocks. -/
theorem parameters_of_minors (x : Vec k n)
    (minors : ∀ i j : Column a, eval x (minor a L i j)=0) : x∈scrollParameters a L := by
  classical
  have rel (i j : Column a) : L x i.1 i.2.castSucc*L x j.1 j.2.succ=L x j.1 j.2.castSucc*L x i.1 i.2.succ := by
    simpa only [minor,upper,lower,map_sub,map_mul,eval_entry,sub_eq_zero] using minors i j
  by_cases has : ∃ i : Column a,L x i.1 i.2.castSucc≠0
  · obtain ⟨c,nz⟩ := has
    let q := L x c.1 c.2.succ/L x c.1 c.2.castSucc
    have step (i : Fin r) (j : Fin (a i)) : L x i j.succ=L x i j.castSucc*q := by
      dsimp only [q]; rw [←mul_div_assoc,eq_div_iff nz,mul_comm _ (L x c.1 c.2.castSucc)]
      exact rel c ⟨i,j⟩
    refine ⟨1,q,fun i ↦ L x i 0,fun i j ↦ ?_⟩
    simp only [one_pow,mul_one]
    induction j using Fin.induction with
    | zero => simp
    | succ j ih => rw [step,ih,Fin.val_castSucc,Fin.val_succ,pow_succ,mul_assoc]
  · push Not at has
    refine ⟨0,1,fun i ↦ L x i (Fin.last (a i)),fun i j ↦ ?_⟩
    cases j using Fin.lastCases with
    | last => simp
    | cast j =>
      have zero := has ⟨i,j⟩
      simpa only [Fin.val_castSucc,zero_pow (Nat.sub_ne_zero_of_lt j.isLt),mul_zero,zero_mul] using zero

/-- The actual scroll parametrization has prime vanishing ideal. -/
theorem parameterIdeal_prime [Infinite k] : (vanishingIdeal k (scrollParameters a L)).IsPrime := by
  classical
  let B := Σ i : Fin r, Fin (a i+1)
  let E := L.trans (LinearEquiv.piCurry k (fun i (_ : Fin (a i+1)) ↦ k)).symm
  let g (b : B) : Poly k (r+2) := X (b.1.castAdd 2) * X ((0:Fin 2).natAdd r)^(a b.1-b.2.val) *
    X ((1:Fin 2).natAdd r)^b.2.val
  let Q (j : Fin n) : Poly k (r+2) := ∑ b : B, C (E.symm (Pi.single b 1) j)*g b
  have vals (y : Vec k (r+2)) : (fun j ↦ eval y (Q j))=E.symm (fun b ↦ eval y (g b)) := by
    let h (b : B) := eval y (g b)
    have decomp : ∑ b : B,h b • Pi.single b (1:k)=h := by
      ext j; simp [Pi.single_apply,mul_ite]
    calc
      _ = ∑ b : B, h b • E.symm (Pi.single b 1) := by ext j; simp [h,Q,mul_comm]
      _ = E.symm h := by rw [←decomp]; simp only [map_sum,map_smul]; rw [decomp]
  have range : scrollParameters a L=(fun y j ↦ eval y (Q j)) '' Set.univ := by
    ext x
    constructor
    · rintro ⟨s,t,u,h⟩
      refine ⟨Fin.append u ![s,t],Set.mem_univ _,?_⟩
      change (fun j ↦ eval (Fin.append u ![s,t]) (Q j))=x
      rw [vals]
      apply E.injective
      rw [E.apply_symm_apply]
      funext b
      change eval (Fin.append u ![s,t]) (g b)=L x b.1 b.2
      simpa only [g,map_mul,map_pow,eval_X,Fin.append_left,Fin.append_right,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_fin_one] using (h b.1 b.2).symm
    · rintro ⟨y,_,rfl⟩
      refine ⟨y ((0:Fin 2).natAdd r),y ((1:Fin 2).natAdd r),fun i ↦ y (i.castAdd 2),fun i j ↦ ?_⟩
      change L (fun j ↦ eval y (Q j)) i j=_
      rw [vals]
      change E (E.symm _) ⟨i,j⟩=_
      rw [E.apply_symm_apply]; simp only [g,map_mul,map_pow,eval_X]
  have bot : vanishingIdeal k (Set.univ : Set (Vec k (r+2)))=⊥ := by
    apply bot_unique
    intro f hf
    exact MvPolynomial.funext (fun x ↦ (hf x (Set.mem_univ _)).trans (map_zero _).symm)
  rw [range,polynomialImage_vanishingIdeal,bot]
  exact Ideal.isPrime_bot.comap _

/-- A closed cone of the expected dimension on which the blocks'
minors vanish is the entire scroll in its given ambient coordinates. -/
theorem scroll_of_minors [Infinite k] {S : Set (Vec k n)} (closed : algebraicSet S)
    (dim : affineDim S=↑(r+1)) (minors : ∀ x∈S,∀ i j : Column a, eval x (minor a L i j)=0) : scroll S := by
  let T := scrollParameters a L
  let P := vanishingIdeal k T
  let I := vanishingIdeal k S
  have sub : S⊆T := fun x hx ↦ parameters_of_minors a L x (minors x hx)
  have le : P≤I := vanishingIdeal_anti_mono sub
  have eq : I=P := by
    by_contra ne
    obtain ⟨f,hf,nf⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne le (Ne.symm ne))
    let _ : P.IsPrime := parameterIdeal_prime a L
    have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor le) (Ideal.Quotient.factor_surjective _)
      (mem_nonZeroDivisors_of_ne_zero (fun h ↦ nf (Ideal.Quotient.eq_zero_iff_mem.mp h)))
      (show Ideal.Quotient.factor le (Ideal.Quotient.mk P f)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hf)
    change affineDim S+1≤affineDim T at drop
    have cap := affineDim_le_of_dimAtMost (scrollParameter_dimension a L)
    rw [dim] at drop
    exact (by exact_mod_cast Nat.not_succ_le_self (r+1) : ¬((r+1:ℕ) : WithBot ℕ∞)+1≤(r+1:ℕ)) (drop.trans cap)
  exact ⟨r,a,L,closed.symm.trans (congrArg (zeroLocus k) eq)⟩

end ScrollBlocks
end DimensionGrowth
