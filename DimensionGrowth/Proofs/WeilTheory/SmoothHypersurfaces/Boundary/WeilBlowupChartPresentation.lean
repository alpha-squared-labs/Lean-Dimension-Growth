/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundaryBlowup
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.CoordinateBlowupChartPresentation

/-! Compare the two coordinate substitutions used at the boundary of
the universal phase with the structure maps of the actual scheme blowup. -/
@[expose] public noncomputable section
open MvPolynomial Stacks.MoreMorphisms Stacks.Kaehler
namespace DimensionGrowth.WeilDeformation
variable (R : Type) [CommRing R]

private abbrev discardEmpty := renameEquiv R (Equiv.emptySum (Fin 0) (Fin 2))
private abbrev chartSubstitution (i : Fin 2) := if i = 0 then boundaryBlowupFirst R else boundaryBlowupSecond R

private theorem chartSubstitution_commutes (i : Fin 2) :
    (discardEmpty R).toAlgHom.comp (blowupChartHom R (Fin 0) (Fin 2) i) =
      (chartSubstitution R i).comp (discardEmpty R).toAlgHom := by
  apply MvPolynomial.algHom_ext
  rintro (j|j)
  · exact j.elim0
  · fin_cases i <;> fin_cases j <;>
      simp [chartSubstitution,boundaryBlowupFirst,boundaryBlowupSecond,discardEmpty,
        blowupChartHom,renameEquiv,mul_comm]

/-- In the chart based on the `i`th coordinate, the structure ring of
Bl_(z,w) A²_R is the polynomial ring, and the pullback of every polynomial
is the substitution used by `principalizeBoundaryPowers`. -/
theorem coordinateIntersectionBlowup_chart (i : Fin 2) :
    ∃ e : coordinateBlowupChartRing R 0 2 i ≃+* Poly R 2,
      ∀ f : Poly R 2, e (coordinateBlowupChartStructureMap R 0 2 i (rename Sum.inr f)) =
        (if i = 0 then boundaryBlowupFirst R else boundaryBlowupSecond R) f := by
  obtain ⟨e,h,_⟩ := exists_coordinateBlowupChartPresentation R 0 2 i
  refine ⟨e.trans (discardEmpty R).toRingEquiv, fun f ↦ ?_⟩
  rw [RingEquiv.trans_apply,h]
  have c := DFunLike.congr_fun (chartSubstitution_commutes R i) (rename Sum.inr f)
  have identity : (rename (fun u : Fin 2 ↦ u)) f = f := rename_id_apply _
  simpa [discardEmpty,AlgHom.comp_apply,renameEquiv,rename_rename,Function.comp_def,identity,chartSubstitution] using c

end DimensionGrowth.WeilDeformation
