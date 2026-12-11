/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ClosedImmersionAffineChartInjective
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.AffineClosedInjectiveVanishing
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceProper
public import StacksFrontier.AlgebraicGeometry.HProjectiveProper.Basic

/-!
# Injective sheaves of `ℤ/ℓℤ`-modules are acyclic on the closed fibre of `P¹`

Let `A` be a henselian local ring, `X = P¹_A`, `X₀` its closed fibre and `𝓘` an injective sheaf
of `ℤ/ℓℤ`-modules on `X_étale`. Then `H^q(X₀, 𝓘|_{X₀}) = 0` for every `q > 0`. This is the
vanishing which the proof of [Stacks, Tag 0A5H] establishes for `P¹_A`.

## Main results

* `subsingleton_H_of_isDenseSubsite` and
  `subsingleton_H_sheafPushforwardContinuous_of_isDenseSubsite`, in the namespace
  `Stacks.Cohomology.DenseSubsiteTransport` — vanishing of the cohomology of an arbitrary abelian
  sheaf moves between a dense subsite and the larger site.
* `Stacks.EtaleCohomology.ConstantTransport.subsingleton_H'_opensToSite_of_subsingleton_H` —
  cohomology over an open subscheme, read on the small étale site of the ambient scheme, from the
  cohomology of the restriction.
* `Stacks.EtaleCohomology.exists_comp_eq_of_adjunction` — injectivity among the objects killed
  by `n` passes to the right adjoint of an additive functor preserving monomorphisms.
* `Stacks.EtaleCohomology.subsingleton_H'_preimage_of_injective` — vanishing over the trace on a
  closed subscheme of an affine open.
* `Stacks.EtaleCohomology.subsingleton_H_closedFibre_projectiveLine_of_injective` — the
  vanishing on the closed fibre of `P¹_A`.

## References

* [Stacks Project, Tag 0A5H](https://stacks.math.columbia.edu/tag/0A5H)
* [Stacks Project, Tag 0A50](https://stacks.math.columbia.edu/tag/0A50)
* [Stacks Project, Tag 03F3](https://stacks.math.columbia.edu/tag/03F3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
open Stacks.Cohomology.ZModSheaf

universe w w' v₁ u₁ v₂ u₂ a u

namespace Stacks.EtaleCohomology

/-- **Stacks Project, Tag 0A5H.** Let `A` be a henselian local ring, `X = P¹_A` with closed
fibre `X₀`, `ℓ` a prime number and `𝓘` an injective sheaf of `ℤ/ℓℤ`-modules on `X_étale`. Then
`H^q_ét(X₀, 𝓘|_{X₀}) = 0` for every `q > 0`. -/
theorem subsingleton_H_closedFibre_projectiveLine_of_injective
    (ℓ : ℕ) (hℓ : ℓ.Prime) (A : Type u) [CommRing A] [HenselianLocalRing A]
    (J : SheafOfModules.{u + 1} (zmodRingSheaf.{u + 1}
      (ProjectiveSpace 1 (Spec (.of A))).smallEtaleTopology ℓ)) [Injective J]
    (q : ℕ) (hq : 0 < q) :
    Subsingleton (Sheaf.H.{u + 1} ((etaleAbelianInverseImage.{u, 0}
      (closedFibreInclusion A (ProjectiveSpace 1 (Spec (.of A)) ↘ Spec (.of A)))).obj
        ((SheafOfModules.toSheaf _).obj J)) q) := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  let X := projectiveSpaceOverRing 1 (.of A)
  let p : X ⟶ Spec (.of A) := X ↘ Spec (.of A)
  let i := closedFibreInclusion A p
  have : IsClosedImmersion i := isClosedImmersion_closedFibreInclusion A p
  let J' : SheafOfModules.{u + 1} (zmodRingSheaf.{u + 1} X.smallEtaleTopology ℓ) := J
  have : Injective J' := ‹Injective J›
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · obtain rfl : q = 1 := by omega
    exact subsingleton_H_one_closedFibre_of_injective A p ℓ J'
  have hstd : ∀ k : Fin 2, IsAffineOpen (ProjectiveSpace.standardOpen 1 (Spec (.of A)) k) :=
    ProjectiveSpace.isAffineOpen_standardOpen 1 (Spec (.of A))
  have : X.IsSeparated := projectiveSpaceOver.isSeparated 1 (Spec (.of A))
  have : IsSeparated (terminal.from X) := Scheme.IsSeparated.isSeparated_terminal_from
  have : IsClosedImmersion (pullback.diagonal (terminal.from X)) :=
    IsSeparated.isClosedImmersion_diagonal
  have : IsAffineHom (pullback.diagonal (terminal.from X)) := inferInstance
  exact ConstantTransport.subsingleton_H_of_subsingleton_H_toMayerVietoris _ _ q
    (subsingleton_H_closedFibre_projectiveLine_of_charts_acyclic A _
      (fun n hn => subsingleton_H'_preimage_of_injective i ℓ J' _ ((hstd 0).inf (hstd 1)) n hn)
      (fun k n hn => subsingleton_H'_preimage_of_injective i ℓ J' _ (hstd k) n hn) q hq2)

end Stacks.EtaleCohomology

end
