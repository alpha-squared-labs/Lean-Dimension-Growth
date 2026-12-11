/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldGaloisIntersections
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisCechGroupSheets

/-! The degree-q cohomology of the (m+1)-fold intersection of a finite Galois
field cover is a product of copies of H^q on that same field, one for each
normalized m-tuple of deck transformations. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.CategoryTheory
namespace DimensionGrowth.EtaleField
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
local notation "J" => (Spec (.of K)).smallEtaleTopology
local notation "Ab" => AddCommGrpCat.{0}
local notation "T" => galoisObject K L
local notation "G" => L ≃ₐ[K] L
local notation "Y" => freeYonedaSheafFunctor (J)
variable (m : ℕ)
local notation "W" => ∏ᶜ fun _ : Fin (m+1) ↦ T
local notation "s" g:arg => galoisCechSheet K L (Fin.cons 1 g)

/-- Sections on a Galois intersection are independent sections on its normalized sheets. -/
def galoisIntersectionSections (F : Sheaf (J) Ab) :
    F.obj.obj (op (W)) ≃ ((Fin m → G) → F.obj.obj (op T)) := by
  let φ := fun v (g : Fin m → G) ↦ F.obj.map (s g).op v
  apply Equiv.ofBijective φ
  constructor
  · intro x y eq
    exact (galoisCechSheet_amalgamate K L F m (φ y)).unique (fun g ↦ congrFun eq g) (fun _ ↦ rfl)
  · intro y
    obtain ⟨x,h,_⟩ := galoisCechSheet_amalgamate K L F m y
    exact ⟨x,funext h⟩

/-- The normalized sheets exhibit the free abelian sheaf on the intersection as a coproduct. -/
def galoisIntersectionFreeYonedaColimit :
    IsColimit (Cofan.mk ((Y).obj (W)) (fun g : Fin m → G ↦ (Y).map (s g))) := by
  let E (F : Sheaf (J) Ab) : ((Y).obj (W) ⟶ F) ≃ (∀ _ : Fin m → G, (Y).obj T ⟶ F) :=
    (freeYonedaSheafSectionsEquiv (J) (W) F).toEquiv.trans
      ((galoisIntersectionSections K L m F).trans
        (Equiv.piCongrRight fun _ ↦ (freeYonedaSheafSectionsEquiv (J) T F).symm.toEquiv))
  have ev (F : Sheaf (J) Ab) (a : (Y).obj (W) ⟶ F) (g : Fin m → G) :
      E F a g = (Y).map (s g) ≫ a := by
    apply (freeYonedaSheafSectionsEquiv (J) T F).injective
    change (freeYonedaSheafSectionsEquiv _ _ F) ((freeYonedaSheafSectionsEquiv _ _ F).symm _) = _
    rw [AddEquiv.apply_symm_apply, freeYonedaSheafSectionsEquiv_naturality_left]
    rfl
  refine Cofan.IsColimit.mk _ (fun c ↦ (E c.pt).symm c.inj) ?_ ?_
  · intro c g
    change (Y).map (s g) ≫ (E c.pt).symm c.inj = c.inj g
    rw [← ev, Equiv.apply_symm_apply]
  · intro c a ha
    apply (E c.pt).injective
    rw [Equiv.apply_symm_apply]
    exact funext fun g ↦ (ev c.pt a g).trans (ha g)

/-- The normalized Galois sheets split every intersection in all actual
cohomology degrees, including with the original arithmetic unit coefficients. -/
def galoisIntersectionUnitsCohomology (q : ℕ) :
    (etaleUnits (Spec (.of K))).H'.{0} q (W) ≃+
      ((Fin m → G) → Sheaf.H.{0} (etaleUnits (Spec (.of L))) q) := by
  classical
  let F := etaleUnits (Spec (.of K))
  letI := Fintype.ofFinite (Fin m → G)
  let e := Abelian.Ext.biproductAddEquiv
    (biconeIsBilimitOfColimitCoconeOfIsColimit (galoisIntersectionFreeYonedaColimit K L m)) F q
  exact e.trans (AddEquiv.piCongrRight fun _ : Fin m → G ↦ etaleObjectUnitsCohomology T q)

/-- Each coordinate is pullback along the corresponding normalized Galois sheet,
followed by the slice identification with the cohomology of its source field. -/
theorem galoisIntersectionUnitsCohomology_apply (q : ℕ)
    (x : (etaleUnits (Spec (.of K))).H'.{0} q (W)) (g : Fin m → G) :
    galoisIntersectionUnitsCohomology K L m q x g =
      etaleObjectUnitsCohomology T q
        (((etaleUnits (Spec (.of K))).cohomologyPresheaf q).map (s g).op x) := rfl

end DimensionGrowth.EtaleField
