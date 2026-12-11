/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ClosedFibreInjectiveReduction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperHenselianFirstCohomologyBijective

/-!
# First cohomology of an injective sheaf of `ℤ/ℓℤ`-modules on the closed fibre

Let `A` be a henselian local ring, `X` proper over `A` with closed fibre `i : X₀ ⟶ X`, `ℓ > 0`,
and `𝓘` an injective sheaf of `ℤ/ℓℤ`-modules on `X_étale`. Then `H¹(X₀, 𝓘|_{X₀}) = 0`. This is
the case `q = 1` of [Stacks, Tag 0A5H], for any `X` proper over `A`.

Injectivity of `𝓘` is used among sheaves annihilated by `ℓ`: the forgetful functor from sheaves
of `ℤ/ℓℤ`-modules to abelian sheaves is fully faithful
(`Stacks.Cohomology.ZModSheaf.toSheafFullyFaithful`) and every abelian sheaf annihilated by `ℓ`
lies in its essential image (`Stacks.Cohomology.ZModSheaf.torsionSheafToModulesIso`).

## Main results

* `Stacks.EtaleCohomology.exists_comp_eq_of_injective_toSheaf` — the extension property of the
  underlying abelian sheaf of an injective sheaf of `ℤ/ℓℤ`-modules.
* `Stacks.EtaleCohomology.subsingleton_H_one_closedFibre_of_injective` — `H¹(X₀, 𝓘|_{X₀}) = 0`,
  the case `q = 1` of [Stacks, Tag 0A5H], for any `X` proper over `A`.

## References

* [Stacks Project, Tag 0A5H](https://stacks.math.columbia.edu/tag/0A5H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.Cohomology.ZModSheaf

universe u

attribute [local instance 3000] Abelian.hasFiniteBiproducts

namespace Stacks.EtaleCohomology

/-- **[Stacks, Tag 0A5H] for `q = 1`, for any `X` proper over `A`.** Let `A` be a henselian local
ring, `p : X ⟶ Spec A` proper with closed fibre `i : X₀ ⟶ X`, `ℓ > 0`, and `𝓘` an injective sheaf
of `ℤ/ℓℤ`-modules on `X_étale`. Then `H¹(X₀, 𝓘|_{X₀}) = 0`. -/
theorem subsingleton_H_one_closedFibre_of_injective (A : Type u) [CommRing A]
    [HenselianLocalRing A] {X : Scheme.{u}} (p : X ⟶ Spec (.of A)) [IsProper p] (ℓ : ℕ)
    [NeZero ℓ] (J : SheafOfModules.{u + 1} (zmodRingSheaf.{u + 1} X.smallEtaleTopology ℓ))
    [Injective J] :
    Subsingleton (Sheaf.H.{u + 1} ((etaleAbelianInverseImage.{u, 0}
      (closedFibreInclusion A p)).obj ((SheafOfModules.toSheaf _).obj J)) 1) :=
  subsingleton_H_one_closedFibre_of_injective_of_finiteEtaleLift A p ℓ
    (fun f _ _ ↦ isEquivalence_finiteEtaleBaseChange_pullback_fst_closedFibreInclusion A p f) J

end Stacks.EtaleCohomology

end
