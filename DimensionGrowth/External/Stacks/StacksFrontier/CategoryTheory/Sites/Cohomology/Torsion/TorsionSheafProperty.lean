/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import StacksCore.Tactic.StacksAttribute

/-! The locally torsion property used by étale cohomological dimension. -/

@[expose] public noncomputable section
open CategoryTheory
universe w v u

namespace Stacks.Torsion
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

section

attribute [local instance 2000] CategoryTheory.CategoryStruct.toQuiver

/-- The property that an abelian sheaf is torsion: every local section is locally annihilated
by a positive integer. -/
@[sga "4 IX 1.1"]
public def torsionSheafProperty : ObjectProperty (Sheaf J AddCommGrpCat.{w}) :=
  fun F ↦ ∀ (U : C) (x : F.obj.obj (Opposite.op U)),
    ∃ R : Sieve U, R ∈ J U ∧
      ∀ (V : C) (f : V ⟶ U), R f →
        ∃ n : ℕ, 0 < n ∧ n • (F.obj.map f.op x) = 0

end

end Stacks.Torsion
