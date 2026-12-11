/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.AbelianBaseChangeQuasiIso

/-! Transport of unbounded étale base change to the ordinary comparison through acyclic resolutions. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.EtaleBaseChange
set_option quotPrecheck false
universe u v
attribute [local instance high] Scheme.hasSheafify_smallEtaleTopology Scheme.wEqualsLocallyBijective_smallEtaleTopology
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 10000] CategoryTheory.Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms
local notation "ZZ" F:arg => (F).mapHomologicalComplex (.up ℤ)

/-- Compute the inverse direction of the Stacks comparison through acyclic resolutions,
allowing any canonically isomorphic choice of the two inverse images. -/
theorem resolutionComparison_quasiIso_of_unbounded {S T X W : Scheme.{u}}
    (f : X ⟶ S) (g : T ⟶ S) (a : W ⟶ X) (b : W ⟶ T) (w : a ≫ f = b ≫ g)
    (V : Sheaf S.smallEtaleTopology AddCommGrpCat.{max (u + 1) v} ⥤ Sheaf T.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) (U : Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v} ⥤ Sheaf W.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) [V.Additive] [U.Additive]
    (eV : V ≅ etaleAbelianInverseImage.{u,v} g) (eU : U ≅ etaleAbelianInverseImage.{u,v} a)
    (β : etaleAbelianDirectImage.{u,v} f ⋙ V ⟶ U ⋙ etaleAbelianDirectImage.{u,v} b)
    (hβ : β = Functor.whiskerLeft _ eV.hom ≫ etaleAbelianBaseChange.{u,v} f g a b w ≫ Functor.whiskerRight eU.inv _)
    (K : CochainComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) ℤ) (hK : CochainComplex.plus _ K)
    (hac : ∀ n, (etaleAbelianDirectImage.{u,v} f).rightAcyclic (K.X n))
    (L : CochainComplex (Sheaf W.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}) ℤ) (hL : CochainComplex.plus _ L)
    (hac' : ∀ n, (etaleAbelianDirectImage.{u,v} b).rightAcyclic (L.X n))
    (χ : (ZZ U).obj K ⟶ L) (hχ : QuasiIso χ)
    (h : IsIso ((etaleAbelianDerivedBaseChange.{u,v} f g a b w).app
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (.up ℤ)).obj K)))) :
    QuasiIso ((β.mapHomologicalComplex (.up ℤ)).app K ≫ (ZZ (etaleAbelianDirectImage.{u,v} b)).map χ) := by
  subst hβ
  let χ₀ := (NatIso.mapHomologicalComplex eU (.up ℤ)).inv.app K ≫ χ
  have : QuasiIso χ₀ := quasiIso_comp (hφ := inferInstance) (hφ' := hχ) _ _
  let i := (NatIso.mapHomologicalComplex (Functor.isoWhiskerLeft
    (etaleAbelianDirectImage.{u,v} f) eV) (.up ℤ)).hom.app K
  have he : (NatTrans.mapHomologicalComplex (Functor.whiskerLeft _ eV.hom ≫
      etaleAbelianBaseChange.{u,v} f g a b w ≫ Functor.whiskerRight eU.inv _) (.up ℤ)).app K ≫
      (ZZ (etaleAbelianDirectImage.{u,v} b)).map χ =
      i ≫ ((NatTrans.mapHomologicalComplex (etaleAbelianBaseChange.{u,v} f g a b w) (.up ℤ)).app K ≫
          (ZZ (etaleAbelianDirectImage.{u,v} b)).map χ₀) := by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    simp [i, χ₀]
  rw [he]
  exact quasiIso_comp (hφ := (inferInstance : QuasiIso ((NatIso.mapHomologicalComplex
    (Functor.isoWhiskerLeft (etaleAbelianDirectImage.{u,v} f) eV) (.up ℤ)).hom.app K)))
    (hφ' := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1
      (isIso_Q_map_etaleAbelianBaseChange_comp_of_quasiIso.{u,v} f g a b w K hK hac L hL hac' χ₀ h)) _ _

end DimensionGrowth.EtaleBaseChange
