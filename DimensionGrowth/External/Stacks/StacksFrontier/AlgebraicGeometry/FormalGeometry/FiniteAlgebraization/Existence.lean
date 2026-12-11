/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.FormalGeometry.FiniteAlgebraization.FromCoherentCompletion
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProper.GrothendieckExistenceProper

/-!
# Grothendieck existence for finite sheaves of algebras

Let `A` be a Noetherian ring complete with respect to an ideal `I` and `f : X ⟶ Spec A` proper.
This file proves `AlgebraicGeometry.AdicFiniteAlgebraAlgebraization A I f`, the hypothesis of the
library's Stacks 09ZT: every compatible system of finite quasi-coherent algebras on the adic
thickenings of `X` is the system of pullbacks of one finite quasi-coherent algebra on `X`, whose
relative spectrum is proper over `Spec A`.

The proof is the one the source gives for 09ZT (with 088E/088F for the module): the pushforwards
of the algebras form a coherent adic system (`AdicFiniteAlgebra.sysAdic`), Grothendieck existence
(Stacks 088C) writes it as the completion of a coherent module `M`, and full faithfulness together
with `Stacks.Algebraization.completionHomLimitEquiv` makes morphisms from coherent modules into
`M` the same as compatible families into the system (`exists_hom_comp_κ`, `eq_of_comp_κ`). That
is exactly the input of `AdicFiniteAlgebra.LiftData`, which produces the algebra; its pullbacks are
identified with the given algebras on sections over affine opens
(`nonempty_algebraPullback_iso_of_sections`).

## Main results

* `AlgebraicGeometry.adicFiniteAlgebraAlgebraization_of_isEquivalence` — from the equivalence of
  Stacks 088C, in the form of `Stacks.Algebraization.isEquivalence_completionFunctor_of_isProper`.
* `AlgebraicGeometry.adicFiniteAlgebraAlgebraization_of_isProper` — unconditionally.

## References

* [Stacks Project, Tag 09ZT](https://stacks.math.columbia.edu/tag/09ZT)
* [Stacks Project, Tag 088C](https://stacks.math.columbia.edu/tag/088C)
* [Stacks Project, Tag 088E](https://stacks.math.columbia.edu/tag/088E)
* [Stacks Project, Tag 088F](https://stacks.math.columbia.edu/tag/088F)
-/

@[expose] public noncomputable section
open CategoryTheory Stacks.Algebraization
universe u
namespace AlgebraicGeometry

/-- **Grothendieck existence for finite sheaves of algebras over a proper base.** Let `A` be a
Noetherian ring complete with respect to an ideal `I` and `f : X ⟶ Spec A` proper. Every
compatible system of finite quasi-coherent algebras on the adic thickenings
`Xₙ = X ×_{Spec A} Spec(A / I^(n+1))` is the system of pullbacks of a single finite
quasi-coherent algebra on `X`, whose relative spectrum is proper over `Spec A`.

This is `adicFiniteAlgebraAlgebraization_of_isEquivalence` with Grothendieck's existence theorem
for coherent modules, Stacks 088C
(`Stacks.Algebraization.isEquivalence_completionFunctor_of_isProper`), as its input. -/
public theorem adicFiniteAlgebraAlgebraization_of_isProper
    (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A) [IsAdicComplete I A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f] :
    AdicFiniteAlgebraAlgebraization A I f :=
  adicFiniteAlgebraAlgebraization_of_isEquivalence A I f
    (isEquivalence_completionFunctor_of_isProper A I f)

end AlgebraicGeometry


end
