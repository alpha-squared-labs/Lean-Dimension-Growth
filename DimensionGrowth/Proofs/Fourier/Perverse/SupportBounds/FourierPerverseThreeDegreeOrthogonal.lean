/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.SupportBounds.FourierPerverseThreeSpaceComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule
public import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.Algebra.Homology.DerivedCategory.HomEqualDegree
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageNoPunctualSections

/-! Three-degree orthogonality from the single point-support Ext² group. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard hasSheafify_over_etaleModules_locallyConstantSections
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ]

section
variable {X : Scheme.{0}} [IsIntegral X] [IsNormal X]
local notation "A₀" => EtaleModules.{0,0} Λ X
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i
local notation "S" i:arg => DerivedCategory.Plus.singleFunctor (A₀) i

private theorem punctualTwoDegrees_to_lisseMinusTwo_zero (K : DerivedCategory.Plus (A₀))
    (le : K.IsLE (-1)) (pNeg : IsPunctualEtaleModule Λ ((H (-2:ℤ)).obj K))
    (p₀ : IsPunctualEtaleModule Λ ((H (-1)).obj K)) (M : A₀)
    (Q : ModuleCat.{1} Λ → Prop) (loc : Stacks.ConstantSheaf.IsLocallyConstantWith Λ X.smallEtaleTopology Q M)
    (f : K ⟶ (S (-2:ℤ)).obj M) : f=0 := by
  let t :=DerivedCategory.Plus.TStructure.t (C := (A₀))
  let L := (t.truncLT (-1)).obj K
  let R := (t.truncGE (-1)).obj K
  let D := (t.triangleLTGE (-1)).obj K
  have dist := t.triangleLTGE_distinguished (-1) K
  have l : L.IsLE (-2) := t.isLE_truncLT_obj K (-1) (-2) (by decide)
  have hι := DerivedCategory.Plus.isIso_homologyMap_truncLTι_app (-1) (-2) (by decide) K
  have pL : IsPunctualEtaleModule Λ ((H (-2:ℤ)).obj L) :=
    pNeg.of_mono ((H (-2:ℤ)).map ((t.truncLTι (-1)).app K))
  have zL : D.mor₁ ≫ f = 0 := by
    have : D.obj₁.IsLE (-2) := l
    apply DerivedCategory.Plus.ι.map_injective
    rw [Functor.map_zero]
    apply DerivedCategory.eq_zero_of_isLE_of_isGE_of_homologyFunctor_map_eq_zero (-2)
    change (H (-2:ℤ)).map (D.mor₁ ≫ f)=0
    let e := (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := (A₀)) (-2)).app M
    apply (cancel_mono e.hom).mp
    rw [zero_comp]
    exact pL.eq_zero_of_isLocallyConstantWith Q loc _
  obtain ⟨g,hg⟩ := Triangle.yoneda_exact₂ D dist f zL
  have geR : R.IsGE (-1) := inferInstanceAs (t.IsGE ((t.truncGE (-1)).obj K) (-1))
  have leR : R.IsLE (-1) := inferInstanceAs (t.IsLE ((t.truncGE (-1)).obj K) (-1))
  obtain ⟨N,⟨e⟩⟩ := DerivedCategory.Plus.exists_iso_singleFunctor_obj_of_isGE_of_isLE R (-1)
  have hπ := DerivedCategory.Plus.isIso_homologyMap_truncGEπ_app (-1) (-1) (by decide) K
  let cmp := asIso ((H (-1)).map ((t.truncGEπ (-1)).app K)) ≪≫ (H (-1)).mapIso e ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := (A₀)) (-1)).app N
  have pN : IsPunctualEtaleModule Λ N := p₀.of_epi cmp.hom
  have zR : g = 0 := by
    apply (cancel_epi e.inv).mp
    rw [comp_zero]
    exact singleFunctor_hom_eq_zero_of_isPunctual_of_isLocallyConstantWith Λ pN Q loc (-1) (-2) (by decide) _
  rw [hg,zR,comp_zero]



/-- For a lisse target in degree −2, the only further obstruction
after generic vanishing in degrees −2 and −1 is an ordinary Ext²
out of the top cohomology sheaf. -/
theorem threeDegrees_to_lisseMinusTwo_zero (K : DerivedCategory.Plus (A₀))
    (le : K.IsLE 0) (p₂ : IsPunctualEtaleModule Λ ((H (-2:ℤ)).obj K))
    (p₁ : IsPunctualEtaleModule Λ ((H (-1:ℤ)).obj K))
    (M : A₀) (Q : ModuleCat.{1} Λ → Prop)
    (loc : Stacks.ConstantSheaf.IsLocallyConstantWith Λ X.smallEtaleTopology Q M)
    (ext₂ : Subsingleton (Abelian.Ext.{1} ((H 0).obj K) M 2))
    (f : K ⟶ (S (-2:ℤ)).obj M) : f=0 := by
  let t := DerivedCategory.Plus.TStructure.t (C := (A₀))
  let D := (t.triangleLTGE 0).obj K
  have d := t.triangleLTGE_distinguished 0 K
  have l : D.obj₁.IsLE (-1) := t.isLE_truncLT_obj K 0 (-1) (by decide)
  have pu (i : ℤ) (hi : i < 0) (p : IsPunctualEtaleModule Λ ((H i).obj K)) :
      IsPunctualEtaleModule Λ ((H i).obj D.obj₁) := by
    have iso := DerivedCategory.Plus.isIso_homologyMap_truncLTι_app 0 i hi K
    exact p.of_mono ((H i).map ((t.truncLTι 0).app K))
  have z : D.mor₁ ≫ f = 0 := punctualTwoDegrees_to_lisseMinusTwo_zero Λ D.obj₁ l
    (pu (-2) (by decide) p₂) (pu (-1) (by decide) p₁) M Q loc _
  obtain ⟨g,hg⟩ := Triangle.yoneda_exact₂ D d f z
  have : D.obj₃.IsGE 0 := inferInstanceAs (t.IsGE ((t.truncGE 0).obj K) 0)
  have : D.obj₃.IsLE 0 := inferInstanceAs (t.IsLE ((t.truncGE 0).obj K) 0)
  obtain ⟨N,⟨e⟩⟩ := DerivedCategory.Plus.exists_iso_singleFunctor_obj_of_isGE_of_isLE D.obj₃ 0
  have is := DerivedCategory.Plus.isIso_homologyMap_truncGEπ_app 0 0 (by decide) K
  let iso := asIso ((H 0).map ((t.truncGEπ 0).app K)) ≪≫ (H 0).mapIso e ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := (A₀)) 0).app N
  let e' := e ≪≫ (S 0).mapIso iso.symm
  have zg : g = 0 := by
    apply (cancel_epi e'.inv).mp
    rw [comp_zero]
    exact Stacks.DerivedCategoryPlus.singleFunctor_hom_eq_zero_of_subsingleton_ext
      _ _ 0 (-2) 2 (by decide) ext₂ _
  rw [hg,zg,comp_zero]

/-- The three-degree adjunction calculation uses one Ext², even when the
two ordinary truncation triangles of the lisse target are non-split. -/
theorem threeDegrees_to_lisseThreeDegrees_zero (K N : DerivedCategory.Plus (A₀))
    (le : K.IsLE 0) (pu : ∀ i : ℤ, -2 ≤ i → i ≤ 0 → IsPunctualEtaleModule Λ ((H i).obj K))
    (geN : N.IsGE (-2)) (leN : N.IsLE 0)
    (ls : ∀ i : ℤ, -2 ≤ i → i ≤ 0 → Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ
      X.smallEtaleTopology ((H i).obj N))
    (ext₂ : Subsingleton (Abelian.Ext.{1} ((H 0).obj K) ((H (-2:ℤ)).obj N) 2))
    (f : K ⟶ N) : f=0 := by
  let t := DerivedCategory.Plus.TStructure.t (C := (A₀))
  let D := (t.triangleLTGE (-1)).obj N
  have d := t.triangleLTGE_distinguished (-1) N
  have geR : D.obj₃.IsGE (-1) := inferInstanceAs (t.IsGE ((t.truncGE (-1)).obj N) (-1))
  have leR : D.obj₃.IsLE 0 := inferInstanceAs (t.IsLE ((t.truncGE (-1)).obj N) 0)
  have lisse (i : ℤ) (hi : -1 ≤ i) (hi' : i ≤ 0) :
      Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ X.smallEtaleTopology ((H i).obj D.obj₃) := by
    have iso := DerivedCategory.Plus.isIso_homologyMap_truncGEπ_app (-1) i hi N
    exact isLocallyConstantWith_of_iso.{0} Λ _ (asIso ((H i).map ((t.truncGEπ (-1)).app N)))
      (ls i (by omega) hi')
  have z : f ≫ D.mor₂=0 := punctualWindow_to_lisseWindow_zero Λ K D.obj₃ le
    (pu (-1) (by decide) (by decide)) (pu 0 (by decide) (by decide)) geR leR _ _
    (lisse (-1) (by decide) (by decide)) (lisse 0 (by decide) (by decide)) _
  obtain ⟨g,hg⟩ := Triangle.coyoneda_exact₂ D d f z
  have : D.obj₁.IsGE (-2) := inferInstanceAs (t.IsGE ((t.truncLT (-1)).obj N) (-2))
  have : D.obj₁.IsLE (-2) := t.isLE_truncLT_obj N (-1) (-2) (by decide)
  obtain ⟨M,⟨e⟩⟩ := DerivedCategory.Plus.exists_iso_singleFunctor_obj_of_isGE_of_isLE D.obj₁ (-2)
  have iso := DerivedCategory.Plus.isIso_homologyMap_truncLTι_app (-1) (-2) (by decide) N
  let h := (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := (A₀)) (-2)).app M
  let e' := e ≪≫ (S (-2:ℤ)).mapIso (h.symm ≪≫ (H (-2:ℤ)).mapIso e.symm ≪≫
    asIso ((H (-2:ℤ)).map ((t.truncLTι (-1)).app N)))
  have zg : g=0 := by
    apply (cancel_mono e'.hom).mp
    rw [zero_comp]
    exact threeDegrees_to_lisseMinusTwo_zero Λ K le (pu (-2) (by decide) (by decide))
      (pu (-1) (by decide) (by decide)) _ _ (ls (-2) (by decide) (by decide)) ext₂ _
  rw [hg,zg,zero_comp]
end

end DimensionGrowth.Fourier
