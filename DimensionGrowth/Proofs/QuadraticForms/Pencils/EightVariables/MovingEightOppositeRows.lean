/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeStrata
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
import Mathlib.Algebra.MvPolynomial.Funext
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianWitness
import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanWeilBound
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! The unmasked opposite-scalar transform in the eight original variables.
The displacement cost, including on a full even scalar row, comes from the
actual geometric Hessian rank at the translated displacement. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.MovingEightOpposite
variable {k : Type} [Field k]

def shiftCost (m : ℕ) : ℕ := if m≤2 then 5 else if m≤4 then 1 else 0

private theorem restrict_cost {k : Type} [Field k] {n j : ℕ} {S T : Set (Vec k n)}
    (sub : S⊆T) (bound : codimAtLeast T j) : codimAtLeast S j := by
  rcases bound with e|⟨fit,small⟩
  · exact Or.inl (Set.subset_empty_iff.mp (e ▸ sub))
  · exact Or.inr ⟨fit,(affineDim_mono sub).trans small⟩

variable [NeZero (2:k)]

/-- The rank-stratum cost survives the inverse of the geometric
coordinate frame and thus holds on the original displacement space. -/
theorem framed_rank_cost [IsAlgClosed k] {F : Poly k 8} (hom : F.IsHomogeneous 3) (e : Vec k 8 ≃ₗ[k] Vec k 8)
    (P : Pencil k 2) (reg : P.regular) (all : ∀ p : Vec k 2,p≠0 → P.matrix p≠0)
    (b : Fin 2 → Poly k 2) (hb : ∀ i,(b i).IsHomogeneous 2) (H : Poly k 2)
    (model : ∀ a y, eval (e (Fin.append a y)) F = dot a (MovingEightPair.output b H y)+MovingEightPair.remainder P y)
    (m : ℕ) : codimAtLeast {h | (hessian F h).rank=m} (shiftCost m) := by
  let G := linearPullback e.toLinearMap F
  have gh := homogeneous_linearPullback e.toLinearMap hom
  have normalized (a : Vec k 3) (y : Vec k 5) : eval (Fin.append a y) G =
      dot a (MovingEightPair.output b H y)+MovingEightPair.remainder P y := (eval_linearPullback ..).trans (model a y)
  have pull (h : Vec k 8) : (hessian G (e.symm h)).rank=(hessian F h).rank := by
    simpa [G] using cubicHessian_rank_surjectivePullback e.toLinearMap e.surjective hom (e.symm h)
  unfold shiftCost
  split_ifs with two four
  · apply restrict_cost (T:=e.symm.toLinearMap ⁻¹' {w | (hessian G w).rank≤2})
    · intro x hx; change (hessian G (e.symm x)).rank≤2; rw [pull]; exact hx.le.trans two
    · exact codimAtLeast_surjectivePreimage _ e.symm.surjective (rank_two_codim gh P reg all b hb H normalized)
  · apply restrict_cost (T:=e.symm.toLinearMap ⁻¹' {w | (hessian G w).rank≤4})
    · intro x hx; change (hessian G (e.symm x)).rank≤4; rw [pull]; exact hx.le.trans four
    · exact codimAtLeast_surjectivePreimage _ e.symm.surjective (rank_four_codim gh P all b H normalized)
  · exact Or.inr ⟨by decide,(affineDim_mono (Set.subset_univ _)).trans_eq (by simp [affineDim_univ])⟩

/-- The regular determinant and the nonzero binary output give a full
Hessian at a geometric displacement, also in positive odd characteristic. -/
theorem framed_effective [Infinite k] {F : Poly k 8} (hom : F.IsHomogeneous 3) (e : Vec k 8 ≃ₗ[k] Vec k 8)
    (P : Pencil k 2) (reg : P.regular) (b : Fin 2 → Poly k 2) (H : Poly k 2) (hH : H.IsHomogeneous 2) (nH : H≠0)
    (model : ∀ a y, eval (e (Fin.append a y)) F = dot a (MovingEightPair.output b H y)+MovingEightPair.remainder P y) :
    effective F=8 := by
  let D := (pencilPolynomial P).det
  have evalD (t : Vec k 2) : eval t D=(P.matrix t).det := by dsimp only [D]; rw [RingHom.map_det,Pencil.eval_matrix]
  obtain ⟨p,np⟩ := reg
  have nd : D≠0 := fun z ↦ np ((evalD p).symm.trans (z ▸ map_zero _))
  obtain ⟨t,hit⟩ : ∃ t : Vec k 2,eval t (D*H)≠0 := by
    by_contra! van
    exact mul_ne_zero nd nH (MvPolynomial.funext fun t ↦ (van t).trans (map_zero _).symm)
  rw [map_mul,evalD] at hit
  have point : ∃ w : k,(movingEightOutputJacobian b H t w).det≠0 := by
    by_cases z : (movingEightOutputJacobian b H t 0).det=0
    · refine ⟨1,?_⟩
      rw [movingEightOutputJacobian_det b H hH,z,zero_sub,mul_one]
      exact neg_ne_zero.mpr (mul_ne_zero (NeZero.ne (2:k)) (right_ne_zero_of_mul hit))
    · exact ⟨0,z⟩
  obtain ⟨w,nw⟩ := point
  let h : Vec k 8 := ![0,0,0,t 0,t 1,w,0,0]
  have coord : (![h 3,h 4] : Vec k 2)=t := by funext i; fin_cases i <;> rfl
  have rank := shift_rank (homogeneous_linearPullback e.toLinearMap hom) P b H
    (fun a y ↦ (eval_linearPullback ..).trans (model a y)) h
  rw [coord,show h 5=w from rfl,rank_of_det_ne_zero nw,rank_of_det_ne_zero (left_ne_zero_of_mul hit),
    cubicHessian_rank_surjectivePullback _ e.surjective hom] at rank
  have upper := (vertex_kernel_rank F).2
  have lower := hessianRank_le_effective hom (e h)
  simp only [Fintype.card_fin,LinearEquiv.coe_toLinearMap] at rank
  omega

private theorem table_budget {a : ℝ × ℕ} (mem : a∈oppositeRankTable 8 shiftCost) : 6*a.1-a.2≤5*(8:ℝ)-16 := by
  rcases oppositeRankTable_mem mem with rfl|⟨m,full,hm,hn,par,rfl⟩
  · norm_num
  have ord : 7≤shiftCost m+2*m := by unfold shiftCost; split_ifs <;> omega
  cases full with
  | false =>
    have cost : (7:ℝ)≤(shiftCost m:ℝ)+2*(m:ℝ) := by exact_mod_cast ord
    simp only [Bool.false_eq_true,ite_false,Nat.add_zero,Nat.cast_add,Nat.cast_sub hn,Nat.cast_ofNat]
    linarith
  | true =>
    obtain ⟨r,er⟩ := par rfl
    have exceptional : 9≤shiftCost m+2*m := by unfold shiftCost; split_ifs <;> omega
    have cost : (9:ℝ)≤(shiftCost m:ℝ)+2*(m:ℝ) := by exact_mod_cast exceptional
    simp only [ite_true,Nat.cast_add,Nat.cast_one,Nat.cast_sub hn,Nat.cast_ofNat]
    linarith

/-- Unmasked opposite scalar on the original finite grid, off zero
displacement. The same bound on the row-table complexity works over every
residue field and for every geometric presentation of this family. -/
theorem unmasked_fitsFifth :
    ∃ B : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 8) (ψ : AddChar k ℂ), F.IsHomogeneous 3 → ψ≠1 → ringChar k≠2 →
      ∀ (e : Vec (Alg k) 8 ≃ₗ[Alg k] Vec (Alg k) 8) (P : Pencil (Alg k) 2), P.regular →
        (∀ p : Vec (Alg k) 2,p≠0 → P.matrix p≠0) →
      ∀ (b : Fin 2 → Poly (Alg k) 2), (∀ i,(b i).IsHomogeneous 2) →
      ∀ (H : Poly (Alg k) 2), H.IsHomogeneous 2 → H≠0 →
        (∀ a y, eval (e (Fin.append a y)) (geometric F)=dot a (MovingEightPair.output b H y)+MovingEightPair.remainder P y) →
      fitsFifth (k:=k) (n:=8) (fun z : Vec k (8+8) ↦ if front (m:=8) (n:=8) z=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front (m:=8) (n:=8) z) (back (m:=8) (n:=8) z)) 2 B := by
  obtain ⟨B,len,rows⟩ := oppositeCubic_rankRows quadraticAndScalarSums_proved 8 shiftCost (fun m _ ↦ by
    unfold shiftCost; split_ifs <;> decide)
  refine ⟨B,?_⟩
  intro k _ _ _ _ F ψ hom nt odd e P reg all b hb H hH nH model
  let ι := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  have gh := hom.map ι
  have effective := (effective_baseChange (E:=Alg k) F).symm.trans (framed_effective gh e P reg b H hH nH model)
  let E : Submodule (Alg k) (Vec (Alg k) 8) := ⊥
  have table := rows k F ψ E hom effective nt odd (fun m ↦
    restrict_cost (fun _ h ↦ h.2) (framed_rank_cost gh e P reg all b hb H model m))
  refine ⟨_,len,fun a mem ↦ table_budget mem,?_⟩
  have test (x : Vec k 8) : geomGrid (E:Set _) x ↔ x=0 := by
    change extendVec ι x=0 ↔ x=0
    simp [extendVec,funext_iff]
  simpa only [test] using table

end DimensionGrowth.MovingEightOpposite
