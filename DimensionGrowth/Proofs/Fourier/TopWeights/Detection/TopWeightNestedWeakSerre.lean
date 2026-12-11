/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightResidualSubquotients
import Mathlib.Tactic.FinCases

/-! A weak Serre class inside a weak Serre full subcategory gives a
weak Serre class in the original category. This permits five-term
compact localization to be tested on actual finite lisse subquotients. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] (P : ObjectProperty C) [P.IsWeakSerreClass]
  (Q : ObjectProperty P.FullSubcategory) [Q.IsWeakSerreClass]

/-- The objects of the ambient category belonging to a class inside a full subcategory. -/
@[expose] def innerClassOnAmbient : ObjectProperty C := fun X ↦ ∃ h : P X, Q ⟨X,h⟩

/-- A five-term exact sequence can be lifted to the first weak Serre
class after proving that its middle term lies there. -/
theorem innerClassOnAmbient_isWeakSerreClass : (innerClassOnAmbient P Q).IsWeakSerreClass := by
  have : PreservesFiniteLimits P.ι := ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass _
  have : PreservesFiniteColimits P.ι := ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass _
  apply (ObjectProperty.isWeakSerreClass_iff_prop_obj₂_of_exact _).mpr
  obtain ⟨Z,hZ⟩ := Q.exists_prop_of_isWeakSerreClass
  refine ⟨⟨Z.obj,Z.property,hZ⟩,?_⟩
  rintro S ex ⟨p₀,q₀⟩ ⟨p₁,q₁⟩ ⟨p₃,q₃⟩ ⟨p₄,q₄⟩
  have p₂ := P.prop_obj₂_of_exact S ex p₀ p₁ p₃ p₄
  have all (i : Fin 5) : P (S.obj i) := by
    fin_cases i <;> first | exact p₀ | exact p₁ | exact p₂ | exact p₃ | exact p₄
  let T : ComposableArrows P.FullSubcategory 4 := P.lift S all
  have hT : T.Exact := by
    have cx : T.IsComplex := by
      constructor
      intro i hi
      apply ObjectProperty.hom_ext
      exact ex.zero i hi
    exact { toIsComplex := cx, exact := fun i hi ↦ P.ι.reflects_exact_of_faithful (T.sc cx i hi) (ex.exact i hi) }
  exact ⟨p₂,Q.prop_obj₂_of_exact T hT q₀ q₁ q₃ q₄⟩

end DimensionGrowth.Deligne
