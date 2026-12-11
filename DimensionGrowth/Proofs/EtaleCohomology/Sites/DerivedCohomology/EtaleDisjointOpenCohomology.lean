/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleComponentSections
public import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! All-degree étale cohomology over a finite disjoint covering family.
The coordinates are the actual restrictions of Mathlib's cohomology presheaf. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.CategoryTheory
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{0}} {I : Type} {U : S.Etale} {W : I → S.Etale} (f : ∀ i, W i ⟶ U)
  [∀ i, Mono (f i).left] (cover : ⋃ i, Set.range (f i).left = Set.univ)
  (disj : Pairwise (fun i j ↦ Disjoint (Set.range (f i).left) (Set.range (f j).left)))
local notation "J" => S.smallEtaleTopology
local notation "Ab" => AddCommGrpCat.{0}
local notation "Sh" => Sheaf J Ab
local notation "freeAb" => freeYonedaSheafFunctor J

/-- The free abelian sheaf on the covered object is the coproduct of the
free abelian sheaves on the disjoint covering objects. -/
def disjointFreeYonedaIsColimit :
    IsColimit (Cofan.mk ((freeAb).obj U) (fun i ↦ (freeAb).map (f i))) := by
  let res (G : Sh) := Scheme.Etale.isLimitSectionsDisjointCover f cover disj G
  let iso (G : Sh) := (res G).conePointUniqueUpToIso
    (AddCommGrpCat.HasLimit.productLimitCone (fun i ↦ G.obj.obj (op (W i)))).isLimit
  let E (G : Sh) : ((freeAb).obj U ⟶ G) ≃ (∀ i, (freeAb).obj (W i) ⟶ G) :=
    (freeYonedaSheafSectionsEquiv J U G).toEquiv.trans (((iso G).addCommGroupIsoToAddEquiv.toEquiv).trans
      (Equiv.piCongrRight fun i ↦ (freeYonedaSheafSectionsEquiv J (W i) G).symm.toEquiv))
  have ev (G : Sh) (a : (freeAb).obj U ⟶ G) (i : I) : E G a i = (freeAb).map (f i) ≫ a := by
    apply (freeYonedaSheafSectionsEquiv J (W i) G).injective
    change (freeYonedaSheafSectionsEquiv _ _ G) ((freeYonedaSheafSectionsEquiv _ _ G).symm _) = _
    rw [AddEquiv.apply_symm_apply,freeYonedaSheafSectionsEquiv_naturality_left]
    exact congrArg (fun g ↦ g (freeYonedaSheafSectionsEquiv J U G a))
      ((res G).conePointUniqueUpToIso_hom_comp (AddCommGrpCat.HasLimit.productLimitCone _).isLimit (Discrete.mk i))
  refine Cofan.IsColimit.mk _ (fun s ↦ (E s.pt).symm s.inj) ?_ ?_
  · intro s i
    change (freeAb).map (f i) ≫ (E s.pt).symm s.inj = s.inj i
    rw [← ev,Equiv.apply_symm_apply]
  · intro s a ha
    apply (E s.pt).injective
    rw [Equiv.apply_symm_apply]
    exact funext fun i ↦ (ev s.pt a i).trans (ha i)

/-- Cohomology of the object splits integrally in every degree for
every abelian sheaf, including sheaves extended by zero. -/
def disjointEtaleCohomology [Finite I] (G : Sh) (n : ℕ) :
    G.H'.{0} n U ≃+ (∀ i, G.H'.{0} n (W i)) := by
  classical
  letI := Fintype.ofFinite I
  exact Abelian.Ext.biproductAddEquiv
    (biconeIsBilimitOfColimitCoconeOfIsColimit (disjointFreeYonedaIsColimit f cover disj)) G n

/-- Each component coordinate is the restriction along its actual
morphism of étale test objects. -/
theorem disjointEtaleCohomology_apply [Finite I] (G : Sh) (n : ℕ) (x : G.H'.{0} n U) (i : I) :
    disjointEtaleCohomology f cover disj G n x i = (G.cohomologyPresheaf n).map (f i).op x :=
  rfl

/-- At a terminal covering target the source of the comparison is actual
global étale cohomology. -/
def globalEtaleCohomologyDisjointComponents [Finite I] (term : IsTerminal U) (G : Sh) (n : ℕ) :
    Sheaf.H.{0} G n ≃+ (∀ i, G.H'.{0} n (W i)) :=
  (G.cohomologyPresheafObjIsoH n term).symm.addCommGroupIsoToAddEquiv.trans
    (disjointEtaleCohomology f cover disj G n)

end DimensionGrowth.EtaleCompactSections
