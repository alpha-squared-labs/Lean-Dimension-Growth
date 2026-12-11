/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteCoefficientExt

/-! Ordinary cohomology of the closed member as the source of the SGA 7
hypercohomology specialization. The comparison respects coefficient maps. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DerivedCategory
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard HasExt.standard
variable {R : Type} [CommRing R] (Z : Scheme.{0}) (q : ℕ)
local notation "M" => ModuleCat.{0} R
local notation "D" => Sheaf Z.smallEtaleTopology M
local notation "Λ" => (constantSheaf Z.smallEtaleTopology M).obj (ModuleCat.of R R)
local notation "Γₘ" => (sheafSections Z.smallEtaleTopology M).obj (op (baseObject Z))
local notation "A" => (singleFunctor D (q:ℤ)).obj Λ
local notation "S" => singleFunctor D 0
local notation "SF" G:arg => (A ⟶ (S).obj G)

private def shiftSource (G : D) :
    SF G ≃+ ShiftedHom ((S).obj Λ) ((S).obj G) (q:ℤ) := by
  let J := shiftFunctor (DerivedCategory D) (q:ℤ)
  let e := ((singleFunctors D).shiftIso (q:ℤ) 0 q (by simp)).app Λ
  let c := (Functor.FullyFaithful.ofFullyFaithful J).homEquiv (X := A) (Y := (S).obj G)
  exact { toEquiv := c.trans (Iso.homCongr e (Iso.refl _))
          map_add' := fun f g ↦ by
            change e.inv ≫ J.map (f+g) ≫ 𝟙 _ = _
            simp [c,J.map_add,Preadditive.comp_add] }

/-- Read a map from a shifted single object as an Ext class. -/
def specialToExt (G : D) :
    SF G ≃+ Abelian.Ext.{1} Λ G q :=
  (shiftSource Z q G).trans Abelian.Ext.homAddEquiv.symm

/-- In every nonnegative degree, the source of global specialization is the
ordinary module-valued derived sections of the special-fibre coefficients. -/
def specialFibreHypercohomology (G : D) :
    SF G ≃+ ↑(((Γₘ).rightDerived q).obj G) :=
  (specialToExt Z q G).trans (constantModuleExt_sections Z G q)

private theorem specialToExt_natural {G G' : D} (f : G ⟶ G') (h : SF G) :
    specialToExt Z q G' (h ≫ (S).map f) =
      (specialToExt Z q G h).comp (Abelian.Ext.mk₀ f) (add_zero _) := by
  have eq {B : D} (v : SF B) : (specialToExt Z q B v).hom = shiftSource Z q B v :=
    Abelian.Ext.homAddEquiv.apply_symm_apply _
  apply Abelian.Ext.ext
  rw [eq,Abelian.Ext.comp_hom,Abelian.Ext.mk₀_hom,ShiftedHom.comp_mk₀,eq]
  let e := ((singleFunctors D).shiftIso (q:ℤ) 0 q (by simp)).app Λ
  let J := shiftFunctor (DerivedCategory D) (q:ℤ)
  change e.inv ≫ J.map (h ≫ (S).map f) ≫ 𝟙 _ = (e.inv ≫ J.map h ≫ 𝟙 _) ≫ J.map ((S).map f)
  simp [Functor.map_comp]

/-- Naturality applies, in particular, to every transition of the original ℓ-adic tower. -/
theorem specialFibreHypercohomology_natural {G G' : D} (f : G ⟶ G') (h : SF G) :
    specialFibreHypercohomology Z q G' (h ≫ (S).map f) =
      ((Γₘ).rightDerived q).map f (specialFibreHypercohomology Z q G h) := by
  change constantModuleExt_sections Z G' q (specialToExt Z q G' (h ≫ (S).map f)) = _
  rw [specialToExt_natural]
  exact constantModuleExt_sections_natural Z f q _

end DimensionGrowth.EtaleNearbyCycles
