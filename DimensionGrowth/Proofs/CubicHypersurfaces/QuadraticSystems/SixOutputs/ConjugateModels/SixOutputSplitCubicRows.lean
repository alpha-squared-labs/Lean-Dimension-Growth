/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputRegularCentreRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputExceptionalSupport
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.ResidualSystems.SingleLineSplitZeroCentreRows
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureMixedSlices

/-! The three parts of the original split six-output nonopposite sum
share the same endpoint masks and the same geometric base plane. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.PureMixedLine
variable {k : Type} [Field k] [Fintype k]

omit [Fintype k] in
private theorem split_base_frame (M : NormalForms k 4 6) (T : Vec k 4 ≃ₗ[k] Vec k 4)
    (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2)
    (vals : ∀ x, M.mapValue (T x) = A (baseLineQuadraticValue x))
    (ker : A.ker = k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1]) :
    ∃ j : Vec k 4 ≃ₗ[k] (Vec k 2 × Vec k 2), ∀ x, M.mapValue x = 0 ↔ (j x).2 = 0 := by
  let j := (T.symm.trans (splitEndpointCoordinates k 2 2)).trans (LinearEquiv.prodComm k _ _)
  refine ⟨j,fun x ↦ ?_⟩
  obtain ⟨t,rfl⟩ := T.surjective x
  rw [vals,zero_iff A u z ker]
  have eq : (j (T t)).2 = binary t := by
    change front (n:=2) (m:=2) (T.symm (T t)) = _
    rw [T.symm_apply_apply]
    funext i
    fin_cases i <;> rfl
  rw [eq]

private theorem split_centres (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
    (M : NormalForms k 4 6) (T : Vec k 4 ≃ₗ[k] Vec k 4) (u : Vec k 2)
    (ψ : AddChar k ℂ) (h l : Vec k 10) :
    let U := {y | M.mapValue (e y).2 ≠ 0}
    scalarPiece ψ F U (fun _ _ b r ↦ b*r*(b+r) ≠ 0) h l =
      (scalarPiece ψ F U (fun _ x b r ↦ regular M T u (e h).2 (e x).2 b r) h l +
        scalarPiece ψ F U (fun _ x b r ↦ exceptional M T u (e h).2 (e x).2 b r) h l) +
      scalarPiece ψ F U (fun _ x b r ↦ b*r*(b+r) ≠ 0 ∧ M.mapValue (e (x+(r/(b+r)) • h)).2 = 0) h l := by
  intro U
  let c (x : Vec k 10) (b r : k) := (e x).2 + (r/(b+r)) • (e h).2
  have move (x : Vec k 10) (b r : k) : (e (x+(r/(b+r)) • h)).2 = c x b r := by
    rw [map_add,map_smul]; rfl
  simp only [scalarPiece,phaseSum,move,←mul_add,←Finset.sum_add_distrib,Set.mem_ofPred_eq]
  apply congrArg _
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [regular,exceptional,show (e x).2+(r/(b+r)) • (e h).2=c x b r from rfl]
  by_cases mask : appendMask U h x <;> by_cases nonopp : b*r*(b+r) ≠ 0 <;>
    by_cases zero : M.mapValue (c x b r) = 0 <;>
    by_cases ray : binary (T.symm (c x b r)) ∈ k ∙ u <;> simp [mask,nonopp,zero,ray]

/-- Uniform rows for the entire nonopposite scalar sum when the residual
cubic is nonzero along the kernel axis or the polar is nonzero on every retained exceptional centre. -/
theorem split_oscillatory_rows :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 10), F.IsHomogeneous 3 → ∀ (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
      (M : NormalForms k 4 6) (T : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k 6)
      (u z : Vec k 2) (g : Vec k 10), z ≠ 0 → 3 < Fintype.card k →
      (∀ x, M.mapValue (T x) = A (baseLineQuadraticValue x)) →
      A.ker = k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1] →
      (∀ a x, eval (e.symm (a,x)) F = dot a (M.mapValue x) + eval x M.residual) →
      (e g).2 = T (baseLineCoordinates k z) →
      (eval g F ≠ 0 ∨ ∀ w : Vec k 10, M.mapValue (e w).2 ≠ 0 →
        binary (T.symm (e w).2) ∈ k ∙ u → w ⬝ᵥ gradientAt F g ≠ 0) →
      ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → ringChar k ≠ 2 → ringChar k ≠ 3 →
        rows (fun d : Vec k (10+10) ↦ scalarPiece ψ F {x | M.mapValue (e x).2 ≠ 0}
          (fun _ _ b r ↦ b*r*(b+r) ≠ 0) (front d) (back d))
          ([(5,0),(6,2),(0,0),(6,3),(13/2,5)] ++
            finiteSupportTable (RationalPlaneZeroCentre.splitCentreRow 6)) B C := by
  obtain ⟨C,b,pos,reg⟩ := regular_rows
  obtain ⟨a,exc⟩ := exceptional_oscillatory_rows
  obtain ⟨d,base⟩ := RationalPlaneZeroCentre.split_zeroCentreRows 6 (by decide)
  refine ⟨C+4+2,b+a+d,by positivity,?_⟩
  intro k _ _ _ _ F hom e M T A u z g nz size vals ker form axis cubic ψ nt odd p3
  obtain ⟨j,ground⟩ := split_base_frame M T A u z vals ker
  have regularPart := reg k F e M T A u z vals ker form ψ nt
  have exceptionalPart := exc k F hom e M T A u z g nz (by omega) vals ker form axis cubic ψ nt odd p3
  have zeroPart := base k F hom e j M form ground ψ nt p3 size
  have nonzero := rows_add pos.le (by norm_num) regularPart exceptionalPart
  obtain ⟨S,cert,cover⟩ := rows_add (by linarith : 0 ≤ C+4) (by norm_num) nonzero zeroPart
  refine ⟨S,cert,fun d ↦ ?_⟩
  obtain ⟨a,ha,member,cap⟩ := cover d
  refine ⟨a,ha,member,?_⟩
  change ‖scalarPiece ψ F {x | M.mapValue (e x).2 ≠ 0} _ (front d) (back d)‖ ≤ _
  rw [split_centres F e M T u ψ (front d) (back d)]
  exact cap

/-- Uniform rows for the entire nonopposite scalar sum when the residual
cubic is nonzero along the kernel axis of a split six-output system. -/
theorem split_cubic_rows :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 10), F.IsHomogeneous 3 → ∀ (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
      (M : NormalForms k 4 6) (T : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k 6)
      (u z : Vec k 2) (g : Vec k 10), z ≠ 0 → 3 < Fintype.card k →
      (∀ x, M.mapValue (T x) = A (baseLineQuadraticValue x)) →
      A.ker = k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1] →
      (∀ a x, eval (e.symm (a,x)) F = dot a (M.mapValue x) + eval x M.residual) →
      (e g).2 = T (baseLineCoordinates k z) → eval g F ≠ 0 →
      ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → ringChar k ≠ 2 → ringChar k ≠ 3 →
        rows (fun d : Vec k (10+10) ↦ scalarPiece ψ F {x | M.mapValue (e x).2 ≠ 0}
          (fun _ _ b r ↦ b*r*(b+r) ≠ 0) (front d) (back d))
          ([(5,0),(6,2),(0,0),(6,3),(13/2,5)] ++
            finiteSupportTable (RationalPlaneZeroCentre.splitCentreRow 6)) B C := by
  obtain ⟨C,B,pos,estimate⟩ := split_oscillatory_rows
  refine ⟨C,B,pos,?_⟩
  intro k _ _ _ _ F hom e M T A u z g nz size vals ker form axis cubic
  exact estimate k F hom e M T A u z g nz size vals ker form axis (Or.inl cubic)

theorem split_cubic_rowBudget (a : ℝ × ℕ)
    (ha : a ∈ ([(5,0),(6,2),(0,0),(6,3),(13/2,5)] ++
      finiteSupportTable (RationalPlaneZeroCentre.splitCentreRow 6))) : 6*a.1-a.2 ≤ 34 := by
  rcases List.mem_append.mp ha with first | last
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at first
    rcases first with rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨i,rfl⟩ := (finiteSupportTable_mem _ _).mp last
  fin_cases i <;> norm_num [RationalPlaneZeroCentre.splitCentreRow]

end DimensionGrowth.PureMixedLine
