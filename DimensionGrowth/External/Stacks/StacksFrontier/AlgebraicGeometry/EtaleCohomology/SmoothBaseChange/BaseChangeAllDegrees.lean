/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.CitedStatements
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.SmallEtaleDerivedIdentity
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.BasePasting
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FromLocalAtSource
public import StacksFrontier.CategoryTheory.Sites.Modules.TorsionSheavesAsZModModules
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.BaseChangeAllDegrees.Etale
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.BaseChangeAllDegrees.EtaleCover

/-!
# Base change in every degree

For a morphism of schemes `f : X ⟶ S` and an integer `n`, the condition `BC(f, n, q)` of
Stacks, Remark 0F02 asks that the base change map `(f')⁻¹ R^q g_* F ⟶ R^q h_* e⁻¹ F` be an
isomorphism for every diagram of two cartesian squares over `f`, every quasi-compact and
quasi-separated `g` and every abelian sheaf `F` annihilated by `n`, in degrees up to `q`. This
file studies the condition in every degree at once, `BaseChangeAllDegrees f n`. It records the
formal properties the second proof of the smooth base change theorem (Stacks, Theorem 0EYU) uses:

* it only depends on `f` up to isomorphism of its source;
* it is stable under composition, by Stacks 0EZS;
* it is étale local on the source and the target, by Stacks 0EZR;
* every étale morphism satisfies it, by Stacks 0EZR applied to the covering of `X` by itself,
  whose local square is an identity square.

## Main definitions

* `Stacks.EtaleCohomology.SmoothBaseChange.BaseChangeAllDegrees` — `BC(f, n, q)` for every `q`.

## Main results

* `Stacks.EtaleCohomology.SmoothBaseChange.BaseChangeAllDegrees.comp` — composition.
* `Stacks.EtaleCohomology.SmoothBaseChange.BaseChangeAllDegrees.of_etaleCover` — étale
  locality.
* `Stacks.EtaleCohomology.SmoothBaseChange.isIso_higherBaseChangeMapAb_of_etale` — base change
  along an étale morphism.

## References

* [Stacks Project, Tag 0F02](https://stacks.math.columbia.edu/tag/0F02)
* [Stacks Project, Tag 0EZR](https://stacks.math.columbia.edu/tag/0EZR)
* [Stacks Project, Tag 0EZS](https://stacks.math.columbia.edu/tag/0EZS)
-/

