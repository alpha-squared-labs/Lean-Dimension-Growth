/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisFlatSupport
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputStandardRows

/-! Nonopposite scalar rows on the original open set for the pure split
six-output model, including the fully flat exceptional frequencies. -/
@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth.SixOutputPureAxis
open SixOutputMixedFrame PureMixedLine
variable {k : Type} [Field k]

/-- Uniform rows for the complete nonopposite scalar piece, including both
original masks, on every split model with vanishing residual after shear. -/
theorem split_rows :
    ∃ (C : ℝ) (B : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 10),F.IsHomogeneous 3 → ∀ (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)),
      (∀ a x,eval (e.symm (a,x)) F=dot a (values x)) → 3<Fintype.card k →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 → ringChar k≠3 →
        rows (fun z : Vec k (10+10) ↦ scalarPiece ψ F {y | values (e y).2≠0}
          (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z))
          ([(5,0),(6,2),(0,0),(6,3),(13/2,5),(7,8)] ++
            finiteSupportTable (RationalPlaneZeroCentre.splitCentreRow 6)) B C := by
  obtain ⟨c,top⟩ := flatSupport_bounds
  obtain ⟨C,B,pos,all⟩ := standard_rows_of_critical 6 (by norm_num) c
  refine ⟨C,B,pos,?_⟩
  intro k _ _ _ _ F hom e form size ψ nt odd p3
  obtain ⟨tc,td⟩ := top (Alg k)
  apply all k F hom e 0 (isHomogeneous_zero _ _ _) (by simpa using form) size ψ nt p3 _ tc td
  intro h l V U py v
  have cap := critical_bounds F e form ψ nt odd h l V U py v
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1≤q := Nat.one_le_cast.mpr Fintype.card_pos
  exact ⟨cap.1.trans (by change q^7≤6*q^7; linarith [pow_nonneg qp.le 7]),fun off ↦
    (cap.2 off).trans (by change q^6*(Real.sqrt q+5)≤6*q^6*Real.sqrt q
                          nlinarith [mul_nonneg (pow_nonneg qp.le 6) (sub_nonneg.mpr (Real.one_le_sqrt.mpr one))])⟩

theorem split_row_budget (r : ℝ × ℕ)
    (hr : r∈([(5,0),(6,2),(0,0),(6,3),(13/2,5),(7,8)] ++
      finiteSupportTable (RationalPlaneZeroCentre.splitCentreRow 6))) : 6*r.1-r.2≤34 := by
  rcases List.mem_append.mp hr with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  obtain ⟨i,rfl⟩ := (finiteSupportTable_mem _ _).mp h
  fin_cases i <;> norm_num [RationalPlaneZeroCentre.splitCentreRow]

end DimensionGrowth.SixOutputPureAxis
