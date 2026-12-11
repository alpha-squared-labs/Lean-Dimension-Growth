/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierOrdinarySurfaceLeray
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleFunctionFieldHigherUnits
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleJacobianDegree

/-! Binary cohomological dimension of algebraic extensions of a geometric rational function field. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth
open EtaleCompactSections EtaleField Stacks.ConstantSheaf Stacks.EtaleCohomology
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "Ab" => AddCommGrpCat.{1}
local notation:max "C₂" S:arg => (constantSheaf (Scheme.smallEtaleTopology S) Ab).obj (AddCommGrpCat.of (ULift.{1} (ZMod 2)))
variable (k E : Type) [Field k] [IsAlgClosed k] [NeZero (2 : k)] [Field E] [Algebra (RatFunc k) E] [Algebra.IsAlgebraic (RatFunc k) E]
local notation "X" => Spec (.of E)
include k in
/-- Tsen and finite étale descent control the constant binary group on every finite étale cover of the function field. -/
theorem fourierFunctionField_finiteEtaleConstant {Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] [IsFinite f] (n : ℕ) :
    Subsingleton (Sheaf.H.{1} (C₂ Y) (n+2)) := by
  let V := Scheme.Etale.mk f
  have : CompactSpace V.left := by
    have : IsAffine Y := isAffine_of_isAffineHom f
    exact inferInstanceAs (CompactSpace Y)
  have van (i : ℕ) : Subsingleton (Sheaf.H.{0} (etaleUnits Y) (i+1)) := by
    have test := compactEtaleUnits_zero_of_fields V (i+1)
    have obj : Subsingleton ((etaleUnits (Spec (.of E))).H'.{0} (i+1) V) := by
      apply test
      intro L _ h _
      obtain ⟨φ,rfl⟩ := Spec.map_surjective h
      let : Algebra E L := φ.hom.toAlgebra
      have : Algebra.FiniteType E L := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
        (inferInstance : LocallyOfFiniteType (Spec.map φ))
      have : FiniteDimensional E L := finite_of_finite_type_of_isJacobsonRing E L
      let : Algebra (RatFunc k) L := (φ.hom.comp (algebraMap (RatFunc k) E)).toAlgebra
      let : IsScalarTower (RatFunc k) E L := .of_algebraMap_eq' rfl
      have : Algebra.IsAlgebraic (RatFunc k) L := Algebra.IsAlgebraic.trans _ E _
      exact algebraicFunctionField_etaleUnits_positive k L i
    exact (etaleObjectUnitsCohomology V (i+1)).symm.injective.subsingleton
  let g := f ≫ Spec.map (CommRingCat.ofHom ((algebraMap (RatFunc k) E).comp (algebraMap k (RatFunc k))))
  have two := twoUnit_of_base g
  have roots := (smallKummer_succ_subsingleton_iff Y 2 (by decide) two (n+1)).2
    ⟨fun y ↦ ⟨0,(van n).elim _ _⟩,fun _ _ _ ↦ (van (n+1)).elim _ _⟩
  let M := (constantSheaf Y.smallEtaleTopology (ModuleCat.{0} (ZMod 2))).obj (ModuleCat.of (ZMod 2) (ZMod 2))
  let c₀ : underlyingAbelian M ≅ etaleRoots Y 2 :=
    constantUnderlyingAbelian («X» := Y) (ModuleCat.of (ZMod 2) (ZMod 2)) ≪≫ etaleModTwoRootsIso Y two
  let H : Sheaf Y.smallEtaleTopology AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} := Sheaf.functorH _ (n+2)
  let c := H.mapIso c₀
  have : Subsingleton (Sheaf.H.{0} (underlyingAbelian M) (n+2)) := ⟨fun x y ↦ c.addCommGroupIsoToAddEquiv.injective (roots.elim _ _)⟩
  exact (fourierFiniteModel_constantCohomology Y (n+2)).symm.injective.subsingleton

/-- Extension by zero along the identity on the full small étale site. -/
def fourierAbelianExtensionId (S : Scheme.{0}) : Stacks.EtaleCohomology.extensionByZero.{0,0} (𝟙 S) ≅ 𝟭 _ := by
  let site : etaleBaseChange (𝟙 S) ≅ 𝟭 S.Etale := NatIso.ofComponents
    (fun V ↦ MorphismProperty.Over.isoMk (asIso (pullback.fst V.hom (𝟙 S)))
      ((pullback.condition (f := V.hom) (g := 𝟙 S)).trans (Category.comp_id _)))
    (fun f ↦ MorphismProperty.Over.Hom.ext (pullback.lift_fst ..))
  let e : etaleAbelianDirectImage.{0,0} (𝟙 S) ≅ 𝟭 _ :=
    Functor.sheafPushforwardContinuousId' site _ _
  let a := etaleAbelianInverseImageDirectImageAdj.{0,0} (𝟙 S)
  let b := a.leftAdjointUniq (Adjunction.id.ofNatIsoRight e.symm)
  exact (extensionByZeroAdj.{0,0} (𝟙 S)).leftAdjointUniq (Adjunction.id.ofNatIsoRight
    ((etaleAbelianInverseImageRestrictionIso.{0,0} (𝟙 S)).symm ≪≫ b).symm)

include k in
theorem fourierFunctionField_lisse (F : Sheaf (X).smallEtaleTopology Ab) (ann : 2 • 𝟙 F = 0)
    (lc : IsFiniteLocallyConstant (X).smallEtaleTopology F) (n : ℕ) :
    Subsingleton (Sheaf.H.{1} F (n+2)) := by
  let H := Sheaf.functorH.{1} (X).smallEtaleTopology (n+2)
  let e := fourierAbelianExtensionId (X)
  have h := fourierOpen_lisseBinary_of_constantCovers (𝟙 (X)) F ann lc (n+2)
  have : Subsingleton (Sheaf.H.{1} ((Stacks.EtaleCohomology.extensionByZero.{0,0} (𝟙 (X))).obj F) (n+2)) := by
    apply h
    intro Y f _ _ m _ _
    have := fourierFunctionField_finiteEtaleConstant k E f n
    let P := etaleAbelianDirectImage.{0,0} f
    let z := (H.mapIso (e.app (P.obj (C₂ Y)))).addCommGroupIsoToAddEquiv.trans
      (fourierFiniteProjection_cohomology f (C₂ Y) (n+2))
    exact z.injective.subsingleton
  exact ⟨fun x y ↦ (H.mapIso (e.app F)).addCommGroupIsoToAddEquiv.symm.injective (this.elim _ _)⟩

section Constructible
variable (K : Type) [Field K]
local notation "S" => Spec (.of K)
local notation "B" => BigEtaleSite.containing (S)
local notation "S₀" => (B).obj (S) (BigEtaleSite.contains_containing (S))
local notation "Λ" => ULift.{1} (ZMod 2)
local notation "A" => ModuleCat.{1} (Λ)
local notation "J" U:arg => SmallEtale.topology (B) (U).obj (U).property
local notation "V" => SmallEtale.sheafEquiv (B) (S) (BigEtaleSite.contains_containing (S)) (A)
local notation "U" => sheafCompose (S).smallEtaleTopology (forget₂ (A) Ab)
local instance : HasLimitsOfSize.{0,0} (A) := hasLimitsOfSizeOfUnivLE _
/-- A constructible binary module over a field is finite locally constant on its entire spectrum. -/
theorem fourierField_constructibleLisse (M : Sheaf (J S₀) (A)) (hc : IsConstructibleModuleSheaf (B) (S₀) (Λ) M) :
    IsFiniteLocallyConstant (S).smallEtaleTopology ((U).obj ((V).functor.obj M)) := by
  classical
  obtain ⟨strata,lisse⟩ := hc ⟨⊤,isAffineOpen_top (S)⟩
  let η := genericPoint (S)
  obtain ⟨i,pt⟩ := Set.mem_iUnion.mp (show η ∈ ⋃ i, Set.range ((B).inclusion.map (strata.inclusion i)).base from strata.covers ▸ trivial)
  let j := strata.inclusion i
  have := strata.isImmersion i
  have : IsOpenImmersion ((B).inclusion.map j) := fourierGenericStratum_isOpenImmersion («X» := (S)) ((B).inclusion.map j) pt
  have surj : Function.Surjective ((B).inclusion.map j) := fun x ↦ (Subsingleton.elim (α := ↥(S)) x η) ▸ pt
  have : IsIso ((B).inclusion.map j) := isIso_of_isOpenImmersion_of_opensRange_eq_top _
    (TopologicalSpace.Opens.ext (Set.range_eq_univ.mpr surj))
  have : IsIso j := isIso_of_reflects_iso j (B).inclusion
  have := SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat.{0,1,0} (B) (Λ)
  have := SmallEtale.hasWeakSheafify_over_moduleCat.{0,1,0} (B) (Λ)
  have h := isFiniteTypeLocallyConstant_smallEtaleSheafPullback (B) (Λ) (inv j) _ (lisse i)
  have c := (smallEtaleSheafPullbackCompIso (B) (S₀) (strata.piece i) (S₀) (inv j) j (A)).app M
  rw [IsIso.inv_hom_id] at c
  exact fourierFiniteLocallyConstant_ab_of_bounded (S₀) (Λ) M
    (isFiniteTypeLocallyConstant_congr (J S₀) (Λ) (c ≪≫ (smallEtaleSheafPullbackIdIso (B) (S₀) (A)).app M) h)
end Constructible

include k in
/-- Every binary étale abelian sheaf on an algebraic extension of k(t) has cohomology zero above one. -/
theorem fourierFunctionField_binaryBound : FourierAnnihilatorBound (X) 2 1 := by
  apply (fourierAnnihilatorBound_iff_constructibleCritical (X) 2 1 (by decide)).mpr
  intro M hc
  let B := BigEtaleSite.containing (X)
  let Λ := ULift.{1} (ZMod 2)
  let P := (SmallEtale.sheafEquiv B (X) (BigEtaleSite.contains_containing (X)) (ModuleCat.{1} Λ)).functor.obj M
  let U := sheafCompose (X).smallEtaleTopology (forget₂ (ModuleCat.{1} Λ) Ab)
  have : U.Additive := U.additive_of_preserves_binary_products
  have ann := fourierBinaryModule_annihilator P
  exact fourierFunctionField_lisse k E (U.obj P) (coefficientAnnihilator_map U ann) (fourierField_constructibleLisse E M hc) 0
end DimensionGrowth
