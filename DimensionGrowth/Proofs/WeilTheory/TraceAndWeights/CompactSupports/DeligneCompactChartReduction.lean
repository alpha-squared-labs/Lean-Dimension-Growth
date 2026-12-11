/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedDeckReduction
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticChartExtension
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSheafExcisionIso
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ThickeningInvariance

/-! Geometric compact cohomology after extension of constants and reduction
of an affine chart. All coefficient maps and root translations use a single
comparison, hence survive the inverse limit and extension to ℚ_ℓ. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
section Compact
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    {X Y Z : Scheme.{0}} (f : X ⟶ Spec (.of F)) (J : CompactificationOf (Over.mk f))
    (g : Y ⟶ X) (v : Y ⟶ Spec (.of Ω)) (sq : IsPullback g v f (specAlgebraMap F Ω))
    (iZ : Z ⟶ Y) [IsClosedImmersion iZ] [Surjective iZ] [QuasiCompact v]
    (vZ : Z ⟶ Spec (.of Ω)) (hbase : iZ ≫ v = vZ)
local notation "H" Λ:arg f₀:arg K:arg i:arg => compactSupportSheafCohomology Λ f₀ K Ω i
local notation "pb" Λ:arg u:arg => etaleModuleInverseImage.{0,0} Λ u

private def compactThickeningIso (K : CompactificationOf (Over.mk v)) (Λ : Type) [CommRing Λ] (i : ℤ) :
    (H Λ v K i) ≅ (pb Λ iZ) ⋙ (H Λ (iZ ≫ v) (K.restrictClosed iZ) i) :=
  (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight
    (etaleModuleInverseImageCompDirectImageIsoOfThickening Λ iZ).symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
      (compactSupportSheafCohomologyRestrictClosedIso Λ v K Ω i iZ).symm

include sq hbase in
/-- A single compactification on the reduced geometric fibre works for all
coefficient rings and all cohomological degrees of the original model. -/
theorem compactSheafIso_afterReduction :
    ∃ K : CompactificationOf (Over.mk vZ), ∀ (Λ : Type) [CommRing Λ] (i : ℤ),
      Nonempty ((H Λ f J i) ≅ (pb Λ (iZ ≫ g)) ⋙ (H Λ vZ K i)) := by
  subst vZ
  let α := sq.isoPullback.hom
  have vv : α ≫ pullback.snd f (specAlgebraMap F Ω) = v := sq.isoPullback_hom_snd
  have gg : α ≫ pullback.fst f (specAlgebraMap F Ω) = g := sq.isoPullback_hom_fst
  have : IsIso α := inferInstanceAs (IsIso sq.isoPullback.hom)
  clear_value α
  subst v
  subst g
  let P := pullback.fst f (specAlgebraMap F Ω)
  let w := pullback.snd f (specAlgebraMap F Ω)
  let J' := compactificationFieldBaseChange f J Ω
  let K := J'.restrictOpen α
  refine ⟨K.restrictClosed iZ, fun Λ _ i ↦ ⟨?_⟩⟩
  let e := compactSupportSheafCohomologyInverseImageIsoOfIsIso Λ w J' Ω i α
  let a : (H Λ f J i) ≅ (pb Λ (α ≫ P)) ⋙ (H Λ (α ≫ w) K i) :=
    compactSupportSheafCohomologyFieldExtensionIso Λ f J Ω Ω i ≪≫
      Functor.isoWhiskerLeft _ e.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (etaleModuleInverseImageCompIso.{0,0} Λ α P).symm _
  exact a ≪≫ Functor.isoWhiskerLeft _ (compactThickeningIso (α ≫ w) iZ K Λ i) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (etaleModuleInverseImageCompIso.{0,0} Λ iZ (α ≫ P)).symm _

end Compact

section Coefficients
variable {k R S F Ω : Type} [Field k] [Fintype k] [CommRing R] [CommRing S]
    [Field F] [Field Ω] [Algebra k R] [Algebra k S] [Algebra F R] [Algebra Ω S] [Algebra F Ω]
    (f : R →+* S) (r s : R) (u v : S) (hr : f r = u) (hs : f s = v)
    (scalars : ∀ c : k, f (algebraMap k R c) = algebraMap k S c)
    (J : CompactificationOf (Over.mk (Spec.algebraMap F R)))
    (K : CompactificationOf (Over.mk (Spec.algebraMap Ω S)))
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ)
local notation "Λ" => ℤ_[ℓ]
local notation "T" => EtaleSpecialization.coefficientTower ℓ ⋙ ModuleCat.uliftFunctor.{1,0} (Λ)
local notation "D" A:arg x:arg y:arg => locallyConstantCoefficient (Λ) (Spec (.of (deckPairRing k x y))) ⋙
  etaleModuleDirectImage.{0,0} (Λ) (Spec.algebraMap A (deckPairRing k x y))
local notation "H" => compactSupportSheafCohomology (Λ) (Spec.algebraMap F R) J Ω i
local notation "H'" => compactSupportSheafCohomology (Λ) (Spec.algebraMap Ω S) K Ω i
local notation "pb" => etaleModuleInverseImage.{0,0} (Λ) (Spec.map (CommRingCat.ofHom f))
local notation "L" => rationalLim.{1} (ℓ := ℓ)
private theorem square_comp {C : Type*} [Category* C] {A B V : C} {x : A ⟶ A} {y : B ⟶ B}
    {z : V ⟶ V} {u : A ⟶ B} {v : B ⟶ V} (a : x ≫ u = u ≫ y) (b : y ≫ v = v ≫ z) :
    x ≫ (u ≫ v) = (u ≫ v) ≫ z := by rw [reassoc_of% a,b,Category.assoc]

private theorem square_map {C V : Type*} [Category* C] [Category* V] (F : C ⥤ V)
    {A B : C} {x : A ⟶ A} {y : B ⟶ B} {u : A ⟶ B} (h : x ≫ u = u ≫ y) :
    F.map x ≫ F.map u = F.map u ≫ F.map y := by rw [← F.map_comp,h,F.map_comp]

include scalars hr hs in
private theorem deckCoefficientsOfCompactPullback (coh : (H) ≅ (pb) ⋙ (H')) :
    ∃ c : (D R r s) ⋙ (H) ≅ (D S u v) ⋙ (H'), ∀ (M : ModuleCat.{1} (Λ)) (g : PhaseDeck k),
      (H).map (arithmeticDeckSheafAction r s (Λ) M g).asHom ≫ c.hom.app M =
        c.hom.app M ≫ (H').map (arithmeticDeckSheafAction u v (Λ) M g).asHom := by
  let p := deckPairMap_permutation (k := k) f r s u v hr hs (Λ)
  refine ⟨Functor.isoWhiskerLeft _ coh ≪≫ Functor.isoWhiskerRight p (H'), fun M g ↦ ?_⟩
  let d := (arithmeticDeckSheafAction r s (Λ) M g).asHom
  have h := deckPairMap_permutation_action f r s u v hr hs scalars (Λ) M g
  exact square_comp (coh.hom.naturality d) (square_map (H') h.symm)

include scalars hr hs in
/-- The rational compact permutation modules agree equivariantly after
pullback to the geometric chart. The isomorphism is induced from all
coefficient reductions, before taking any character space. -/
theorem deckRationalComparisonOfCompactPullback (coh : (H) ≅ (pb) ⋙ (H')) :
    ∃ e : (L).obj ((T) ⋙ (D R r s) ⋙ (H)) ≅ (L).obj ((T) ⋙ (D S u v) ⋙ (H')),
      ∀ g : PhaseDeck k, (arithmeticDeckRationalAction r s J Ω ℓ i g).asHom ≫ e.hom =
        e.hom ≫ (arithmeticDeckRationalAction u v K Ω ℓ i g).asHom := by
  obtain ⟨c,dc⟩ := deckCoefficientsOfCompactPullback f r s u v hr hs scalars J K ℓ i coh
  let a := Functor.isoWhiskerLeft (T) c
  refine ⟨(L).mapIso a, fun g ↦ ?_⟩
  have h : (arithmeticDeckTowerAction r s J Ω ℓ i g).asHom ≫ a.hom =
      a.hom ≫ (arithmeticDeckTowerAction u v K Ω ℓ i g).asHom := by
    apply NatTrans.ext
    funext n
    exact dc ((T).obj n) g
  exact square_map (L) h

end Coefficients
end DimensionGrowth.Deligne
