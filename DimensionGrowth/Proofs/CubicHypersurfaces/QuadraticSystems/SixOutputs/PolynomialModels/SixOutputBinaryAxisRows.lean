/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputBinaryAxisOscillation
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputBinaryAxisSupport
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputStandardRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputBinaryAxisOscillation

/-! Complete nonopposite table in the original split presentation of
a binary residual with a simple zero at the rank-one axis. -/
public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.SixOutputBinaryAxis
open SixOutputMixedFrame
variable {k : Type} [Field k] [Fintype k]

private theorem partition (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
    (ψ : AddChar k ℂ) (h l : Vec k 10) :
    let S := {y | values (e y).2 ≠ 0}
    let p := (e h).2
    scalarPiece ψ F S (fun _ y b r ↦ SixOutputPureAxis.keep p (e y).2 b r) h l =
      scalarPiece ψ F S (fun _ y b r ↦ SixOutputPureAxis.keep p (e y).2 b r ∧ ((e y).2+(r/(b+r)) • p) 3 ≠ 0) h l +
      scalarPiece ψ F S (fun _ y b r ↦ keep p (e y).2 b r) h l := by
  intro S p
  simp only [scalarPiece,phaseSum,←mul_add,←Finset.sum_add_distrib,Set.mem_ofPred_eq,keep]
  apply congrArg _
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have part (A B D : Prop) (v : ℂ) (i : Decidable (A ∧ B)) (j : Decidable (A ∧ B ∧ ¬D))
      (m : Decidable (A ∧ B ∧ D)) : @ite ℂ _ i v 0 = @ite ℂ _ j v 0 + @ite ℂ _ m v 0 := by
    by_cases A <;> by_cases B <;> by_cases D <;> simp_all
  exact part (appendMask S h y) (SixOutputPureAxis.keep p (e y).2 b r)
    (((e y).2+(r/(b+r)) • p) 3 = 0) _ _ _ _

/-- The two-parameter exceptional levels give a half-power saving off
the union of two linear subspaces of codimension eight. -/
theorem criticalControl [NeZero (2:k)] [NeZero (3:k)] (F : Poly k 10)
    (hom : F.IsHomogeneous 3) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (b c d : k) (nb : b ≠ 0)
    (form : ∀ a x, eval (e.symm (a,x)) F = dot a (values x) + residual b c d x)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (p3 : ringChar k ≠ 3) :
    SixOutputPureAxis.criticalControl F e ψ (SixOutputPureAxis.binaryFlatSupport (Alg k)) 6 := by
  intro h l V U py v
  dsimp only
  let q := residueSize k
  have qp : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have root : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr one
  have upper : Real.sqrt q ≤ q := by nlinarith [Real.sq_sqrt qp.le, sq_nonneg (Real.sqrt q-1)]
  have osc := nondegenerate_bound F hom e b c d nb form ψ nt odd p3 h l
  have trivial := degenerate_uniform_bound F e b c d form ψ nt h l py
  rw [partition]
  constructor
  · apply (norm_add_le ..).trans ((add_le_add osc trivial).trans ?_)
    change 4*q^6*Real.sqrt q+2*q^7 ≤ 6*q^7
    have hq := mul_le_mul_of_nonneg_left upper (show 0 ≤ 4*q^6 by positivity)
    linarith only [hq,show 4*q^6*q=4*q^7 by ring]
  · intro off
    have nonzero : tangentCovector e l 2≠0 ∨ normalCovector e l 3≠0 ∨ (e h).2 0*(e h).2 3≠0 := by
      by_contra! all
      apply off
      have zero : U=0 := (show normalCovector e l 3=U from congrFun v 3).symm.trans all.2.1
      rw [v,zero]
      exact SixOutputPureAxis.binary_flat_extend _ _ _ _ _ py all.1 all.2.2
    have bound := degenerate_bound F e b c d form ψ nt h l py nonzero
    apply (norm_add_le ..).trans ((add_le_add osc bound).trans ?_)
    change 4*q^6*Real.sqrt q+2*q^6 ≤ 6*q^6*Real.sqrt q
    nlinarith [mul_nonneg (pow_nonneg qp.le 6) (sub_nonneg.mpr root)]

/-- Every shift and every frequency of the original double-endpoint
transform is covered by an admissible row. -/
theorem split_rows :
    ∃ (C : ℝ) (B : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 10),F.IsHomogeneous 3 → ∀ (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
      (b c d : k), b≠0 → (∀ a x,eval (e.symm (a,x)) F=dot a (values x)+residual b c d x) → 3<Fintype.card k →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 → ringChar k≠3 →
        rows (fun z : Vec k (10+10) ↦ scalarPiece ψ F {y | values (e y).2≠0}
          (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z))
          ([(5,0),(6,2),(0,0),(6,3),(13/2,5),(7,8)] ++
            finiteSupportTable (RationalPlaneZeroCentre.splitCentreRow 6)) B C := by
  obtain ⟨n,top⟩ := SixOutputPureAxis.binaryFlatSupport_bounds
  obtain ⟨C,B,pos,all⟩ := SixOutputPureAxis.standard_rows_of_critical 6 (by norm_num) n
  refine ⟨C,B,pos,?_⟩
  intro k _ _ _ _ F hom e b c d nb form size ψ nt odd p3
  obtain ⟨tc,td⟩ := top (Alg k)
  apply all k F hom e (residualPoly b c d) (residualPoly_hom b c d) _ size ψ nt p3 _ tc td
    (criticalControl F hom e b c d nb form ψ nt odd p3)
  intro a x
  exact (form a x).trans (congrArg (dot a (values x)+·) (residual_eval b c d x).symm)

end DimensionGrowth.SixOutputBinaryAxis
