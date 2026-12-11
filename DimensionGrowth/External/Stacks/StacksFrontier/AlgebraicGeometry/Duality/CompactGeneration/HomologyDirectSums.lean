module

public import StacksFrontier.AlgebraicGeometry.Duality.QuasiCoherentAdjoint.HomologyCoproducts

/-!
# Cohomology preserves direct sums

Let `A` be a Grothendieck abelian category, so that direct sums indexed by any `J` in its own
universe are exact (Grothendieck's axiom AB4). Then the cohomology functors of the derived category
*preserve* `J`-indexed direct sums: not merely `Hⁿ(⨁ⱼ Kⱼ) ≅ ⨁ⱼ Hⁿ(Kⱼ)`, but the canonical
comparison assembled from the injections is an isomorphism. For cochain complexes this is
`Stacks.HomologyColimit.preservesColimitsOfShape_homologyFunctor`, and for short complexes it is
Mathlib's instance `ShortComplex.instPreservesColimitsOfShapeHomologyFunctor`.

## Main results

* `Stacks.Duality.preservesColimitsOfShape_derivedHomologyFunctor` — the cohomology functors of
  the derived category of a Grothendieck abelian category preserve `J`-indexed direct sums.
* `Stacks.Duality.isLE_sigmaObj` and `Stacks.Duality.isGE_sigmaObj` — a direct sum of objects of
  `D(A)` lying in degrees `≤ n`, respectively in degrees `≥ n`, again lies in those degrees.

## Implementation notes

The passage from cochain complexes to the derived category uses that `DerivedCategory.Q`
preserves direct sums (`Stacks.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts`) and is
essentially surjective, so every `Discrete J`-diagram in `D(A)` is isomorphic to the image of one
in `C(A)`, where the statement is the cochain-complex one read through
`DerivedCategory.homologyFunctorFactors`.

## References

* [Stacks Project, Tag 08DT](https://stacks.math.columbia.edu/tag/08DT)
* [Stacks Project, Tag 0A5L](https://stacks.math.columbia.edu/tag/0A5L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w' w v u

namespace Stacks.Duality

/-! ### Direct sums in the derived category -/

section

variable (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  [HasDerivedCategory.{w'} A] {J : Type w}

/-- **Cohomology on the derived category preserves direct sums.** Direct sums in `D(A)` are
computed by termwise direct sums of complexes, because the localization `Q : C(A) ⥤ D(A)`
preserves them, and cohomology of a termwise direct sum is the direct sum of the cohomologies. -/
theorem preservesColimitsOfShape_derivedHomologyFunctor (n : ℤ) :
    PreservesColimitsOfShape (Discrete J) (DerivedCategory.homologyFunctor A n) where
  preservesColimit {F} := by
    have hQ := Stacks.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts A J
    set C : Discrete J ⥤ CochainComplex A ℤ :=
      Discrete.functor fun j => DerivedCategory.Q.objPreimage (F.obj ⟨j⟩) with hC
    have hfac : PreservesColimit C (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor A n) :=
      have := Stacks.HomologyColimit.preservesColimitsOfShape_homologyFunctor
        (A := A) (J := Discrete J) (ComplexShape.up ℤ) n
      preservesColimit_of_natIso _ (DerivedCategory.homologyFunctorFactors A n).symm
    have : PreservesColimit (C ⋙ DerivedCategory.Q) (DerivedCategory.homologyFunctor A n) :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves DerivedCategory.Q (colimit.isColimit C))
        (isColimitOfPreserves (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor A n)
          (colimit.isColimit C))
    exact preservesColimit_of_iso_diagram _
      (Discrete.natIso (F := C ⋙ DerivedCategory.Q) (G := F) fun j =>
        DerivedCategory.Q.objObjPreimageIso (F.obj j))

end

/-! ### Cohomological bounds and direct sums -/

section Bounds

/-- A direct sum of zero objects is a zero object: its identity vanishes, because it does so on
every coprojection. -/
theorem isZero_sigmaObj {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {J : Type w}
    (X : J → C) [HasCoproduct X] (hX : ∀ j, IsZero (X j)) : IsZero (∐ X) := by
  refine (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun j ↦ ?_)
  rw [comp_zero, Category.comp_id]
  exact (hX j).eq_of_src _ _

variable (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  [HasDerivedCategory.{w'} A] {J : Type w}

attribute [local instance] Stacks.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory

/-- If the degree-`i` cohomology of every member of a family vanishes, so does that of their
direct sum: cohomology preserves direct sums, and a direct sum of zero objects is zero. -/
theorem isZero_homologyFunctor_sigmaObj (K : J → DerivedCategory A) (i : ℤ)
    (hK : ∀ j, IsZero ((DerivedCategory.homologyFunctor A i).obj (K j))) :
    IsZero ((DerivedCategory.homologyFunctor A i).obj (∐ K)) :=
  have := preservesColimitsOfShape_derivedHomologyFunctor A (J := J) i
  (isZero_sigmaObj (fun j ↦ (DerivedCategory.homologyFunctor A i).obj (K j)) hK).of_iso
    (PreservesCoproduct.iso (DerivedCategory.homologyFunctor A i) K)

/-- **A direct sum of objects of `D(A)` lying in degrees `≤ n` lies in degrees `≤ n`.** -/
theorem isLE_sigmaObj (K : J → DerivedCategory A) (n : ℤ) (hK : ∀ j, (K j).IsLE n) :
    (∐ K).IsLE n :=
  (DerivedCategory.isLE_iff _ n).2 fun i hi ↦
    isZero_homologyFunctor_sigmaObj A K i fun j ↦
      have := hK j
      DerivedCategory.isZero_of_isLE (K j) n i hi

/-- **A direct sum of objects of `D(A)` lying in degrees `≥ n` lies in degrees `≥ n`.** -/
theorem isGE_sigmaObj (K : J → DerivedCategory A) (n : ℤ) (hK : ∀ j, (K j).IsGE n) :
    (∐ K).IsGE n :=
  (DerivedCategory.isGE_iff _ n).2 fun i hi ↦
    isZero_homologyFunctor_sigmaObj A K i fun j ↦
      have := hK j
      DerivedCategory.isZero_of_isGE (K j) n i hi

end Bounds

end Stacks.Duality

end
