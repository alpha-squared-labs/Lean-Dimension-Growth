/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.Data.ENat.Basic
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsion.TorsionSheafProperty

/-! Absolute étale cohomological dimension (Stacks 0F0Q). -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- The least `d` with `Q a n` for all `a` satisfying `T a` and all `n > d` is attained, and
lies below `d` exactly when `d` is such a bound. -/
theorem sInf_etaleBounds_le_iff {α : Type*} {T : α → Prop} {Q : α → ℕ → Prop} (d : ℕ∞) :
    sInf {d : ℕ∞ | ∀ a, T a → ∀ n : ℕ, d < (n : ℕ∞) → Q a n} ≤ d ↔
      ∀ a, T a → ∀ n : ℕ, d < (n : ℕ∞) → Q a n := by
  refine ⟨fun h a ha n hn => ?_, fun h => sInf_le h⟩
  exact csInf_mem (s := {d : ℕ∞ | ∀ a, T a → ∀ n : ℕ, d < (n : ℕ∞) → Q a n})
    ⟨⊤, fun _ _ _ hn => by simp at hn⟩ a ha n (h.trans_lt hn)

/-- A bound for étale cohomology of all torsion abelian sheaves on `X`. -/
public abbrev IsEtaleCohomologyBound (X : Scheme.{u})
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1}]
    [HasExt.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})]
    (d : ℕ∞) : Prop :=
  ∀ (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}),
    Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F →
      ∀ q : ℕ, d < (q : ℕ∞) → Subsingleton (Sheaf.H.{u + 1, u + 1} F q)

/-- **Stacks Project, Tag 0F0Q.** The least degree above which the étale cohomology
of every torsion abelian sheaf on a quasi-compact, quasi-separated scheme vanishes. -/
@[stacks 0F0Q]
public def etaleCohomologicalDimension (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1}]
    [HasExt.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})] : ℕ∞ :=
  sInf {d : ℕ∞ | IsEtaleCohomologyBound X d}

/-- The cohomological dimension is no greater than any étale cohomology bound. -/
public theorem etaleCohomologicalDimension_le (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1}]
    [HasExt.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})]
    (d : ℕ∞) (hd : IsEtaleCohomologyBound X d) :
    etaleCohomologicalDimension X ≤ d :=
  sInf_le hd

/-- The cohomological dimension itself is an étale cohomology bound. -/
public theorem isEtaleCohomologyBound_etaleCohomologicalDimension
    (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1}]
    [HasExt.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})] :
    IsEtaleCohomologyBound X (etaleCohomologicalDimension X) :=
  (sInf_etaleBounds_le_iff _).1 le_rfl

/-- A number bounds the cohomological dimension exactly when it bounds the
cohomology of every torsion abelian sheaf. -/
public theorem etaleCohomologicalDimension_le_iff
    (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1}]
    [HasExt.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})]
    (d : ℕ∞) :
    etaleCohomologicalDimension X ≤ d ↔ IsEtaleCohomologyBound X d :=
  sInf_etaleBounds_le_iff d

end AlgebraicGeometry.Scheme
