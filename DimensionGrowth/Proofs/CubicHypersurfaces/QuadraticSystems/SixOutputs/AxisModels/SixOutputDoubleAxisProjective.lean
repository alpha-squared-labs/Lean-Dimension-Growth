/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputDoubleAxisFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputDoubleAxisSpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputCubicAxisProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputDoubleAxisRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSimpleAxisProjective

/-! Transport the double-root scalar rows to the original residue-field
cubic, using a deleted space independent of the additive character. -/
public noncomputable section
open Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth
open SixOutputMixedFrame

/-- A split table satisfying the six-output budget transfers to the
original residue field, even when the marked presentation was geometric. -/
theorem sixOutput_doubleAxis_effective_of_splitRows (T : List (ℝ × ℕ))
    (budget : ∀ a∈T,6*a.1-a.2≤34)
    (table : ∃ (C : ℝ) (B : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 10),F.IsHomogeneous 3 → ∀ (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
      (c d : k), c≠0 → (∀ a x,eval (e.symm (a,x)) F=dot a (values x)+SixOutputBinaryAxis.residual 0 c d x) →
      3<Fintype.card k → ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 → ringChar k≠3 →
        rows (fun z : Vec k (10+10) ↦ scalarPiece ψ F {y | values (e y).2≠0}
          (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) T B C) :
    SingleLineEffectiveRowsOn 6 (fun _ _ M ↦ sixOutputDoubleAxisSystem M) := by
  obtain ⟨C,B,pos,estimate⟩ := table
  refine ⟨3,22,B,T,C,pos.le,fun a ha ↦ (budget a ha).trans (by norm_num),?_⟩
  intro k _ _ F high geo model
  have large : 3<ringChar k := (le_max_left ..).trans_lt high
  let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
  let : NeZero (3:k) := ⟨fun h ↦ large.not_ge
    (Nat.le_of_dvd (by decide) ((ringChar.spec k 3).mp (by simpa using h)))⟩
  have size : 3<Fintype.card k :=
    large.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨e,c,d,nc,form⟩ := sixOutput_doubleAxis_polynomialFrame (Finset.univ : Finset k)
    (by simpa using size) geo.1 model
  obtain ⟨Z,comp,cod,mask⟩ := simpleAxis_deletedLocus e
  refine ⟨Z,comp,cod,fun ψ nt ↦ ?_⟩
  obtain ⟨S,cert,cap⟩ := estimate k F geo.1 e c d nc (by simpa [SixOutputBinaryAxis.residual] using form)
    size ψ nt (by omega) (by omega)
  refine ⟨S,cert,fun v ↦ ?_⟩
  obtain ⟨a,ha,inside,bound⟩ := cap v
  refine ⟨a,ha,inside,?_⟩
  by_cases h : front v=0
  · simpa only [h,ite_true,norm_zero] using (norm_nonneg _).trans bound
  · simpa only [h,ite_false,mask] using bound

/-- The double-root model has uniform rows over the counting prime. -/
theorem sixOutput_doubleAxis_rows :
    SingleLineEffectiveRowsOn 6 (fun _ _ M ↦ sixOutputDoubleAxisSystem M) :=
  sixOutput_doubleAxis_effective_of_splitRows _ SixOutputPureAxis.split_row_budget SixOutputDoubleAxis.split_rows

/-- All original vertex dimensions and all heights over an arbitrary
fixed number field for the marked double-root family. -/
theorem sixOutput_doubleAxis_sharp (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ geomNormal F 4 6 sixOutputDoubleAxisSystem) :=
  sixOutput_singleLine_sharp_of_systemTests (fun _ _ ↦ sixOutputDoubleAxisSystem)
    (fun _ _ _ _ h ↦ ⟨h.1,h.2.1,h.2.2.1⟩) sixOutput_doubleAxis_systemTests sixOutput_doubleAxis_rows K n

end DimensionGrowth
