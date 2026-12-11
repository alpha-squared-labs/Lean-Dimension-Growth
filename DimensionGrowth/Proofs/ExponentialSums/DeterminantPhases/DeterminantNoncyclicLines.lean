/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantPowerMinors
import DimensionGrowth.Proofs.Algebra.Polynomials.PowerSubstitution
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests

/-! Unless every member is noncyclic, a matrix pencil has at most
six noncyclic parameters. The assertion also holds for arbitrary
injective sets of parameters from the original residue field. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

theorem determinantNoncyclic_finiteParameters {T : Type} (S : Finset T) (f : T → k)
    (inj : Function.Injective f) (J K : Mat k 3)
    (bad : ∀ t∈S, ¬LinearIndependent k (![1,J+f t • K,(J+f t • K)^2] : Fin 3 → Mat k 3))
    (some : ∃ s : k, LinearIndependent k (![1,J+s • K,(J+s • K)^2] : Fin 3 → Mat k 3)) :
    S.card≤6 := by
  obtain ⟨s,good⟩ := some
  obtain ⟨u,v,nz⟩ := (flagFrame_rank_iff_minor _ 3).mp ((determinantPowerMatrix_cyclic _).mp good)
  let B : Mat (Poly k 1) 3 := Matrix.of fun i j ↦ C (J i j)+X (0 : Fin 1)*C (K i j)
  let P := ((determinantPowerMatrix B).submatrix u v).det
  have degree : P.totalDegree≤6 := by
    apply (determinantPowerMatrix_minorDegree B (d:=1) _ u v).trans (by decide)
    intro i j
    apply (totalDegree_add ..).trans (max_le (by simp) ?_)
    exact (totalDegree_mul ..).trans (by simp)
  let q := powerSubstitution 1 P
  have cap : q.natDegree≤6 :=
    (show q.natDegree≤P.totalDegree from by simpa using powerSubstitution_degree (by decide : 1≤1) P).trans degree
  have atB (t : k) : B.map (eval (fun _ ↦ t))=J+t • K := by
    ext i j
    simp [B,Matrix.map_apply]
  have val (t : k) : q.eval t=((determinantPowerMatrix (J+t • K)).submatrix u v).det := by
    change (powerSubstitution 1 P).eval t=_
    rw [powerSubstitution_eval,show (fun i : Fin 1 ↦ t^(1:ℕ)^i.val)=(fun _ ↦ t) by simp,←atB,
      ←determinantPowerMatrix_map]
    exact (eval (fun _ ↦ t)).map_det _
  have nonzero : q≠0 := fun zero ↦ nz ((val s).symm.trans (by simp [zero]))
  apply le_trans _ ((Multiset.toFinset_card_le q.roots).trans (q.card_roots'.trans cap))
  apply Finset.card_le_card_of_injOn f _ inj.injOn
  intro t mem
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots nonzero).mpr
  change q.eval (f t)=0
  rw [val]
  by_contra det
  exact bad t mem ((determinantPowerMatrix_cyclic _).mpr ((flagFrame_rank_iff_minor _ 3).mpr ⟨u,v,det⟩))

/-- Passing to the reciprocal parameter detects the direction of
an entire noncyclic pencil without adjoining a rational eigenvalue. -/
theorem determinantNoncyclic_direction [Infinite k] (J K : Mat k 3)
    (dense : ∀ t : k, ¬LinearIndependent k (![1,J+t • K,(J+t • K)^2] : Fin 3 → Mat k 3)) :
    ¬LinearIndependent k (![1,K,K^2] : Fin 3 → Mat k 3) := by
  intro good
  let g := Infinite.natEmbedding k
  let f (i : Fin 7) : k := g (i.val+1)-g 0
  have inj : Function.Injective f := by
    intro a b eq
    have same := congrArg (·+g 0) eq
    simp only [f,sub_add_cancel] at same
    exact Fin.ext (Nat.add_right_cancel (g.injective same))
  have bad (i : Fin 7) : ¬LinearIndependent k (![1,K+f i • J,(K+f i • J)^2] : Fin 3 → Mat k 3) := by
    have nz : f i≠0 := fun z ↦ Nat.succ_ne_zero i.val (g.injective (sub_eq_zero.mp z))
    have scale : K+f i • J=f i • (J+(f i)⁻¹ • K) := by
      rw [smul_add,smul_smul,mul_inv_cancel₀ nz,one_smul,add_comm]
    rw [scale,determinantPowerMatrix_cyclic_smul _ _ nz]
    exact dense _
  have cap := determinantNoncyclic_finiteParameters Finset.univ f inj K J (fun i _ ↦ bad i)
    ⟨0,by simpa only [zero_smul,add_zero] using good⟩
  exact (by decide : ¬7≤6) (by simpa only [Finset.card_univ,Fintype.card_fin] using cap)

end DimensionGrowth
