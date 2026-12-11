/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositeDegreeVanishing

/-! The antidiagonal criterion for ordinary derived functors used in the
étale to Zariski change of topology. -/

public section
open CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth

theorem fourierCompositeCohomology_zero {A B E : Type*} [Category A] [Category B] [Category E]
    [Abelian A] [Abelian B] [Abelian E] [EnoughInjectives A] [EnoughInjectives B]
    (F : A ⥤ B) (G : B ⥤ E) [F.Additive] [G.Additive] [F.PreservesInjectiveObjects]
    (X : A) (n : ℕ)
    (h : ∀ q ≤ n, IsZero ((G.rightDerived (n-q)).obj ((F.rightDerived q).obj X))) :
    IsZero (((F ⋙ G).rightDerived n).obj X) :=
  Stacks.CompositeDegreeVanishing.isZero_rightDerived_comp_obj_of_isZero F G X n h

end DimensionGrowth
