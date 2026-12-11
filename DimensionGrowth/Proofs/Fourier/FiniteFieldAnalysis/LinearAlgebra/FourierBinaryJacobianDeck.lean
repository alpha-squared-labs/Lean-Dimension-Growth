/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveTateQuotient
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientFrobenius
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.GlobalSectionsClosed.InverseImage
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleBinaryFirstLocalization
public import StacksFrontier.CategoryTheory.Sites.UniverseLiftCohomology

/-! The geometric deck action on the project's own binary H¹ agrees with the
action on the mod-two quotient of the Jacobian Tate module. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CurveGraph Stacks.EtaleCohomology Stacks.AbelianGroup Stacks.Sheaves.UniverseLift
open scoped Pointwise
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleSiteComparison
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse
local notation "Ab₀" => AddCommGrpCat.{0}
local notation "Ab₁" => AddCommGrpCat.{1}
local notation "R" => ZMod 2
local notation "U" => AddCommGrpCat.uliftFunctor.{1,0}
local notation "Λ₀" => AddCommGrpCat.of (ZMod 2)
local notation "Λ₁" => (U).obj (Λ₀)
variable {X : Scheme.{0}}
local notation "J" => X.smallEtaleTopology
local notation "F" => constantModTwoAbelian X
local notation "G" => etaleConstantSheaf.{0,0} X (R)
local notation "L" => sheafCompose (J) (U)
local notation "e" => uliftSheafFunctorConstantSheafIso.{1,0} (J) (Λ₀)

private theorem uniqueBinaryIso {D : Sheaf (J) (Ab₁)} (v w : D ≅ (G)) : v.hom = w.hom := by
  let h := fullyFaithfulUliftSheafFunctor.{1,0} (J)
  let auto := (e) ≪≫ v.symm ≪≫ w ≪≫ (e).symm
  have small := iso_hom_eq_of_mono_binaryConstant (𝟙 (F)) (h.preimageIso auto) (Iso.refl _)
  have eq := congrArg (L).map small
  change (uliftSheafFunctor.{1,0} (J)).map (h.preimage auto.hom) = (uliftSheafFunctor.{1,0} (J)).map (𝟙 (F)) at eq
  rw [h.map_preimage,CategoryTheory.Functor.map_id] at eq
  apply (cancel_epi ((e) ≪≫ v.symm).hom).mp
  apply (cancel_mono (e).inv).mp
  simpa only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id,auto] using eq.symm

variable (a : X ≅ X)
local notation "P₀" => isoRestriction a (Ab₀)
local notation "P₁" => isoRestriction a (Ab₁)
local notation "c₀" => asIso (isoRestrictionConstant a (Ab₀) (Λ₀))
local notation "c₁" => asIso (isoRestrictionConstant a (Ab₁) (Λ₁))
local notation "p₁" => Sheaf.H.pullback.{1,1,1,0,1,0,1} (P₁) (isoRestrictionConstant a (Ab₁) (AddCommGrpCat.of (ULift.{1} ℤ)))
private def deckSite : smallEtaleBaseChange a.hom ≅ etaleBaseChange a.hom := by
  unfold Stacks.EtaleCohomology.smallEtaleBaseChange DimensionGrowth.EtaleCompactSections.etaleBaseChange
  exact Iso.refl _
local notation "site" => deckSite a
local notation "β" => stacksRestrictionIso a.hom a (site) (Ab₁)

private theorem bigBinaryDeck (x : Sheaf.H.{1} (G) 1) :
    etaleConstantCohomologyPullback a.hom (R) 1 x = Sheaf.H.map.{1,1,0,1} (c₁).inv 1 ((p₁) (G) 1 x) := by
  have coe := stacksRestrictionIso_constant a.hom a (site) (Λ₁)
  have h : (β).hom.app (G) ≫ (c₁).inv = ((etaleAbelianInverseImageConstantIso.{0,0} a.hom).app (Λ₁)).hom := by
    apply (cancel_epi ((etaleAbelianInverseImageConstantIso.{0,0} a.hom).app (Λ₁)).inv).mp
    change _ ≫ (β).hom.app ((constantSheaf (J) (Ab₁)).obj (Λ₁)) ≫ _ = _
    rw [← Category.assoc,coe,Iso.inv_hom_id]
    exact (c₁).hom_inv_id
  rw [← stacksRestrictionMap_eq_isoPullback a.hom a (site) (G) 1 x]
  let y := etaleCohomologyRestrictionMap.{0,0,1} a.hom (G) 1 x
  change Sheaf.H.map _ 1 y = Sheaf.H.map _ 1 (Sheaf.H.map _ 1 y)
  exact (congrArg (fun z ↦ Sheaf.H.map.{1,1,0,1} z 1 y) h.symm).trans
    (Sheaf.H.map_comp_apply ((β).hom.app (G)) (c₁).inv y)

/-- The comparison is simultaneous for all deck automorphisms of the curve. -/
def binaryFirstLargeEquiv (X : Scheme.{0}) :
    binaryOrdinaryFirst X ≃+ Sheaf.H.{1} (etaleConstantSheaf.{0,0} X (ZMod 2)) 1 :=
  (binaryOrdinaryFirstUnderlying X).trans ((smallEtaleClassLift (constantModTwoAbelian X) 1).trans
    (((Sheaf.functorH.{1} _ 1).mapIso (uliftSheafFunctorConstantSheafIso.{1,0} X.smallEtaleTopology (Λ₀))).addCommGroupIsoToAddEquiv))

theorem binaryFirstLargeEquiv_deck (x : binaryOrdinaryFirst X) :
    binaryFirstLargeEquiv X (binaryOrdinaryFirstPullback a x) =
      etaleConstantCohomologyPullback a.hom (R) 1 (binaryFirstLargeEquiv X x) := by
  let y := (binaryOrdinaryFirstUnderlying X) x
  let z := Sheaf.H.pullback.{0,0,0,0,1,0,1} (P₀) (isoRestrictionConstant a (Ab₀) (AddCommGrpCat.of (ULift.{0} ℤ))) (F) 1 y
  let lift := smallEtaleClassLift (F) 1
  let t := Sheaf.H.map (e).hom 1
  change t (lift ((binaryOrdinaryFirstUnderlying X) ((binaryOrdinaryFirstUnderlying X).symm (Sheaf.H.map.{0,0,0,1} (c₀).inv 1 z)))) = _
  rw [AddEquiv.apply_symm_apply,bigBinaryDeck]
  let : (J).PreservesSheafification (U) := (smallEtaleCoefficientLiftProperties X).1
  let : (L).PreservesInjectiveObjects := (smallEtaleCoefficientLiftProperties X).2
  have nat := coefficientLift_map.{0,1} (J) (c₀).inv 1 z
  have sq : (L).map (c₀).inv ≫ (e).hom = (P₁).map (e).hom ≫ (c₁).inv :=
    uniqueBinaryIso ((L).mapIso (c₀).symm ≪≫ (e)) ((P₁).mapIso (e) ≪≫ (c₁).symm)
  change t (smallEtaleClassLift _ 1 (Sheaf.H.map.{0,0,0,1} (c₀).inv 1 z)) =
    Sheaf.H.map.{1,1,0,1} (c₁).inv 1 ((p₁) (G) 1 (t (lift y)))
  change Sheaf.H.map (e).hom 1 (smallEtaleClassLift _ 1 (Sheaf.H.map.{0,0,0,1} (c₀).inv 1 z)) = _
  rw [nat]
  change Sheaf.H.map (e).hom 1 (Sheaf.H.map ((L).map (c₀).inv) 1 (smallEtaleClassLift _ 1 z)) = _
  rw [← Sheaf.H.map_comp_apply,sq,Sheaf.H.map_comp_apply,coefficientLift_isoPullback a (F) 1 y]
  exact congrArg (Sheaf.H.map.{1,1,0,1} (c₁).inv 1) (Sheaf.H.pullback_naturality (P₁) _ (e).hom (lift y)).symm

variable {K : Type} [Field K] [IsAlgClosed K] (f : X ⟶ Spec (.of K))
    [IsCurve K f] [Smooth f] [IsProper f] [NeZero (2 : K)] (dim : topologicalKrullDim X ≤ 1)
local notation "D" => picardDegreeZero K f dim
local notation "T" => tateModule (D) 2
local notation "N" => ((2 : ℤ_[2]) ^ 1) • (⊤ : Submodule ℤ_[2] (T))
local notation "g" b:arg w:arg => picardDegreeZeroPullback f dim (b).hom w

/-- Modulo two, the actual project group on the proper curve carries the
pullback action of the Jacobian Tate lattice, simultaneously for all automorphisms. -/
theorem exists_binaryFirstTateDeck :
    ∃ E : (T) ⧸ (N) ≃+ binaryOrdinaryFirst X, ∀ (b : X ≅ X) (w : b.hom ≫ f = f) x,
      E (Submodule.mapQ (N) (N) (tateModuleMap 2 (g b w)) (pow_smul_top_le_comap_tateModuleMap 1 (g b w)) x) =
        binaryOrdinaryFirstPullback b (E x) := by
  obtain ⟨v,nat⟩ := exists_curveFirstTateQuotient f dim 2 (isUnit_iff_ne_zero.mpr (NeZero.ne _)) 1
  let equivBin := binaryFirstLargeEquiv X
  refine ⟨v.trans equivBin.symm,?_⟩
  intro b w x
  apply equivBin.injective
  change equivBin (equivBin.symm (v _)) = equivBin (binaryOrdinaryFirstPullback b (equivBin.symm (v x)))
  rw [equivBin.apply_symm_apply]
  refine (nat b.hom w x).trans ?_
  refine (congrArg (etaleConstantCohomologyPullback b.hom (ZMod 2) 1) (equivBin.apply_symm_apply (v x)).symm).trans ?_
  exact (binaryFirstLargeEquiv_deck b (equivBin.symm (v x))).symm

variable {V : Scheme.{0}} (j : V ⟶ X) [IsOpenImmersion j]
local notation "bd" => {x : X // x ∉ Set.range j}

/-- With one geometric puncture every boundary section is constant, so forgetting
compact support is an isomorphism on the original binary first cohomology. -/
def binaryFirstOneBoundary [Subsingleton (bd)] : binaryCompactFirst j ≃ₗ[ZMod 2] binaryOrdinaryFirst X := by
  haveI : IsIntegral X := (‹IsCurve K f›).toIsIntegral
  let id := Equiv.refl (bd)
  have inj : Function.Injective (binaryFirstToOrdinary j) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨v,hv⟩ := (binaryFirstLocalization_exact j f id x).mp hx
    rw [← hv,binaryFirstFromBoundary_eq_zero]
    by_cases ne : Nonempty (bd)
    · exact ⟨v ne.some,fun i ↦ congrArg v (Subsingleton.elim i _)⟩
    · exact ⟨0,fun i ↦ (ne ⟨i⟩).elim⟩
  exact LinearEquiv.ofBijective _ ⟨inj,binaryFirstToOrdinary_surjective j f id⟩

omit [IsProper f] [NeZero (2 : K)] in
theorem binaryFirstOneBoundary_deck [Subsingleton (bd)] (b : X ≅ X)
    (pres : ∀ x, x ∈ Set.range j ↔ b.hom x ∈ Set.range j) (x : binaryCompactFirst j) :
    binaryFirstOneBoundary f j (ParameterProjectiveLine.binaryCompactFirstPullback j b pres x) =
      binaryOrdinaryFirstPullback b (binaryFirstOneBoundary f j x) :=
  binaryFirstToOrdinary_pullback j b pres x

end DimensionGrowth.Fourier
