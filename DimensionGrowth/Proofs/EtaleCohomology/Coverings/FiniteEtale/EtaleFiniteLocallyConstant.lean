/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleDenseSubsite
public import StacksFrontier.CategoryTheory.Sites.LocallyConstant.Defs
public import StacksFrontier.CategoryTheory.Sites.Representable.SheafifiedYonedaSubcanonical
import StacksFrontier.CategoryTheory.Sites.LocallyConstant.DenseSubsite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.RepresentabilityDescent

/-! Stacks 03RV on the dense subsite, starting from local constancy on the original site. -/

public section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.Deligne

/-- A finite locally constant sheaf on the original site acquires a finite étale
representative on the bounded site by effective descent (SGA 4 IX, 2.2). -/
theorem boundedRepresentative_of_finiteLocallyConstant (X : Scheme.{0}) (B : BigEtaleSite.{0})
    (h : B.Contains X) (F : Sheaf X.smallEtaleTopology (Type 1))
    (hc : Stacks.ConstantSheaf.IsFiniteLocallyConstant X.smallEtaleTopology F) :
    ∃ A : SmallEtale B X h, IsFinite (B.inclusion.map A.obj.hom) ∧
      Nonempty ((((SmallEtale.toEtaleSite B X h).sheafPushforwardContinuous (Type 1)
        (SmallEtale.topology B X h) X.smallEtaleTopology).obj F) ≅
        (Sheaf.sheafifiedYoneda (SmallEtale.topology B X h)).obj A) :=
  (Stacks.EtaleCohomology.isFiniteLocallyConstant_iff_finiteEtaleRepresentable B ⟨X, h⟩ _).mp
    ((SmallEtale.isFiniteLocallyConstant_iff_toEtaleSite B X h F).mp hc)

end DimensionGrowth.Deligne
