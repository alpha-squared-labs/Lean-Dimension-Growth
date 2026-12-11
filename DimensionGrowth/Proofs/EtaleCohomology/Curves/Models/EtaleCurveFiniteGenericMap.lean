/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveGenericMapExtension
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperCurveProductFormula
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! A nonconstant proper morphism from a Noetherian integral curve is
finite. An input map at its generic point with nonclosed image therefore
extends to a finite morphism of smooth proper curves. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections

variable {X Y : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
  (dim : topologicalKrullDim X = 1)

include dim in
/-- Every proper closed subset of an integral Noetherian curve is finite. -/
theorem integralCurve_finite_closed_subset (Z : Set X) (closed : IsClosed Z)
    (proper : genericPoint X ∉ Z) : Z.Finite := by
  let U : X.Opens := ⟨Zᶜ,closed.isOpen_compl⟩
  let : Nonempty U := ⟨⟨_,proper⟩⟩
  have fin := TauCeti.AlgebraicGeometry.CodimensionOnePoint.finite_setOfPred_notMem U
  apply (fin.image Subtype.val).subset
  intro x hx
  have cl := curve_closedPoint_of_ne_generic dim.le (show x ≠ genericPoint X from fun e ↦ proper (e ▸ hx))
  refine ⟨curveClosedEquivCodimensionOne dim ⟨x,cl⟩,?_,rfl⟩
  exact fun h ↦ h hx

include dim in
/-- A proper morphism from an integral Noetherian curve whose generic image
is nonclosed is finite, including in positive characteristic. -/
theorem properCurveMap_finite (h : X ⟶ Y) [IsProper h]
    (generic : ¬ IsClosed ({h (genericPoint X)} : Set Y)) : IsFinite h := by
  have : LocallyQuasiFinite h := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro y
    by_cases hy : IsClosed ({y} : Set Y)
    · apply integralCurve_finite_closed_subset dim _ (hy.preimage h.continuous)
      intro mem
      exact generic ((Set.mem_singleton_iff.mp mem).symm ▸ hy)
    · apply (Set.finite_singleton (genericPoint X)).subset
      intro x mem
      by_contra off
      have cl := h.isClosedMap _ (curve_closedPoint_of_ne_generic dim.le off)
      rw [Set.image_singleton,Set.mem_singleton_iff.mp mem] at cl
      exact hy cl
  exact IsFinite.of_isProper_of_locallyQuasiFinite h

include dim in
/-- Extend a function-field-valued point with nonclosed image to a finite
morphism over the base. The source and target structure maps are proper. -/
theorem smoothProperCurve_extendFiniteMap {k : Type} [Field k] (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] (g : Y ⟶ Spec (.of k)) [IsProper g]
    (φ : Spec X.functionField ⟶ Y)
    (over : φ ≫ g = X.fromSpecStalk (genericPoint X) ≫ f)
    (generic : ¬ IsClosed ({φ (IsLocalRing.closedPoint (X.presheaf.stalk (genericPoint X)))} : Set Y)) :
    ∃ h : X ⟶ Y, IsFinite h ∧ h ≫ g = f ∧ X.fromSpecStalk (genericPoint X) ≫ h = φ := by
  obtain ⟨h,fac,res⟩ := smoothCurve_extendGenericMap f dim.le g φ over
  have : IsProper (h ≫ g) := fac ▸ ‹IsProper f›
  have : IsProper h := IsProper.of_comp h g
  refine ⟨h,properCurveMap_finite dim h ?_,fac,res⟩
  let z := IsLocalRing.closedPoint (X.presheaf.stalk (genericPoint X))
  have eq : φ z = h (genericPoint X) := calc
    _ = (X.fromSpecStalk (genericPoint X) ≫ h) z := congrArg (fun m : Spec X.functionField ⟶ Y ↦ m z) res.symm
    _ = h (X.fromSpecStalk (genericPoint X) z) := rfl
    _ = _ := congrArg h Scheme.fromSpecStalk_closedPoint
  exact eq ▸ generic

end DimensionGrowth.EtaleCompactSections
