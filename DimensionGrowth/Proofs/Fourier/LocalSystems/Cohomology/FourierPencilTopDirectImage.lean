/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveModelCohomology
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierIrreducibleProperCurve
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositeDegreeCorner

/-! The top Leray group of a proper pencil. A finite cover of the base
curve may permute the geometric top classes of the generic fibre. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry Opposite
namespace DimensionGrowth
open Stacks EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

section Corner
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] DerivedIndexing.commShiftRightDerivedFunctorPlus
  DerivedIndexing.natTransCommShiftRightDerivedFunctorPlusUnit
  DerivedIndexing.isTriangulated_rightDerivedFunctorPlus
variable {A B E : Type*} [Category A] [Category B] [Category E] [Abelian A] [Abelian B] [Abelian E]
  [EnoughInjectives A] [EnoughInjectives B]

/-- The ordinary top derived functor of a composite with bounded base and
relative cohomology, for arbitrary nonnegative degrees m and r. -/
def fourierCompositeTopOfBounds (F : A ⥤ B) (G : B ⥤ E) [F.Additive] [G.Additive]
    [F.PreservesInjectiveObjects] (X : A) (m r : ℕ)
    (base : ∀ (Y : B) q, m < q → IsZero ((G.rightDerived q).obj Y))
    (rel : ∀ q, r < q → IsZero ((F.rightDerived q).obj X)) :
    ((F ⋙ G).rightDerived (m+r)).obj X ≅ (G.rightDerived m).obj ((F.rightDerived r).obj X) := by
  let K := F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj X)
  let D := G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let t := DerivedCategory.Plus.TStructure.t (C := B)
  have : K.IsGE 0 := Functor.isGE_rightDerivedFunctorPlus_obj F _ 0
  have : K.IsLE (r : ℤ) := by
    rw [← DerivedCategory.Plus.isLE_ι_obj_iff]
    simpa only [K,zero_add] using BoundedCohomologicalDimension.isLE_rightDerivedFunctorPlus_single F X r 0
      (fun q hq ↦ rel q (by omega))
  have single (Y : B) (q j : ℤ) (hi : (m : ℤ) < j-q) :
      IsZero ((DerivedCategory.homologyFunctor E j).obj (D.obj ((DerivedCategory.Plus.singleFunctor B q).obj Y))) := by
    apply (CompositeDegreeVanishing.isZero_homology_rightDerivedFunctorPlus_single_iff G _ _ _).mpr
    rw [DerivedIndexing.isZero_rightDerivedPlus_obj_iff G (show j-q = ((j-q).toNat : ℤ) by omega)]
    exact base Y _ (by omega)
  let n : ℤ := (m : ℤ)+r
  let Hn := DerivedCategory.homologyFunctor E n
  have edge := CompositeDegreeVanishing.isIso_homology_map_truncGEπ_of_isLE D m single K r r
    (t.isGE_of_ge K _ 0 (by omega))
  let T := (t.truncGE r).obj K
  have : T.IsLE (r : ℤ) := by
    rw [← DerivedCategory.Plus.isLE_ι_obj_iff,DerivedCategory.isLE_iff]
    intro j hj
    have := DerivedCategory.Plus.isIso_homologyMap_truncGEπ_app r j (by omega) K
    exact (DerivedCategory.Plus.isZero_homology_of_isLE K r j hj).of_iso
      (asIso ((DerivedCategory.Plus.homologyFunctor _ j).map ((t.truncGEπ r).app K))).symm
  let ex := BoundedCohomologicalDimension.exists_iso_plus_singleFunctor_obj T r
  let e := ex.choose_spec.some
  let H := DerivedCategory.Plus.homologyFunctor B r
  have := DerivedCategory.Plus.isIso_homologyMap_truncGEπ_app r r le_rfl K
  let one := e ≪≫ (DerivedCategory.Plus.singleFunctor B r).mapIso
    (((DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := B) r).app ex.choose).symm ≪≫
      (H.mapIso e).symm ≪≫ (asIso (H.map ((t.truncGEπ r).app K))).symm)
  let M := H.obj K
  let zero := (DerivedCategory.Plus.singleFunctor B 0).obj M
  let shift := (((DerivedCategory.Plus.singleFunctors B).shiftIso (-(r : ℤ)) r 0 (by omega)).app M).symm
  exact (DerivedIndexing.rightDerivedIso (F ⋙ G) (m+r)).app X ≪≫
    Hn.mapIso (DerivedCategory.Plus.ι.mapIso ((DerivedIndexing.rightDerivedPlusCompIso F G).app
      ((DerivedCategory.Plus.singleFunctor A 0).obj X))) ≪≫
    @asIso _ _ _ _ (Hn.map (D.map ((t.truncGEπ r).app K))) edge ≪≫
    Hn.mapIso (D.mapIso (one ≪≫ shift) ≪≫ (D.commShiftIso (-(r : ℤ))).app zero) ≪≫
    ((DerivedCategory.homologyFunctor E 0).shiftIso (-(r : ℤ)) n m (by dsimp [n]; omega)).app (D.obj zero) ≪≫
    ((DerivedIndexing.rightDerivedIso G m).app M).symm ≪≫
    (G.rightDerived m).mapIso ((DerivedIndexing.rightDerivedIso F r).app X).symm
end Corner

local notation "F₂" => ZMod 2
local notation "M" => ModuleCat.{0} F₂
local notation:max "L" Z:arg => (constantSheaf (Scheme.smallEtaleTopology Z) M).obj (ModuleCat.of F₂ F₂)
local notation:max "Γ" S:arg => (sheafSections (Scheme.smallEtaleTopology S) M).obj (op (baseObject S))
variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]

/-- Once the higher images vanish above r, the degree r+2 group of the pencil
is the degree-two cohomology of its r-th direct image. -/
def fourierPencilTopDirectImage {X S : Scheme.{0}} (c : S ⟶ Spec (.of K)) [IsProper c]
    (dim : topologicalKrullDim S ≤ 1) (f : X ⟶ S) (F : Sheaf X.smallEtaleTopology M) (r : ℕ)
    (rel : ∀ q, r < q → IsZero (((push f F₂).rightDerived q).obj F)) :
    Sheaf.H.{0} (underlyingAbelian F) (2+r) ≃+ Sheaf.H.{0} (underlyingAbelian (((push f F₂).rightDerived r).obj F)) 2 := by
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace c
  have : IsNoetherian S := { __ := LocallyOfFiniteType.isLocallyNoetherian c }
  have bound : FourierAnnihilatorBound S 2 2 := by
    simpa only [pow_one] using fourierGeometricQcqsVanishing 1 c (by simpa using dim) 1
  let D := push f F₂
  have := EtaleNearbyCycles.pullback_finiteLimits (R := F₂) f
  have : D.PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((etaleBaseChange f).sheafAdjunctionContinuous M S.smallEtaleTopology X.smallEtaleTopology)
  let e : (etaleBaseChange f).obj (baseObject S) ≅ baseObject X :=
    MorphismProperty.Over.isoMk (asIso (pullback.snd (𝟙 S) f)) (Category.comp_id _)
  let cf : D ⋙ Γ S ≅ Γ X := (sheafSections X.smallEtaleTopology M).mapIso e.op.symm
  have z (G : Sheaf S.smallEtaleTopology M) (q : ℕ) (hq : 2 < q) : IsZero (((Γ S).rightDerived q).obj G) := by
    let van := fourierModuleCohomology_zero_of_annihilator G bound (coefficientAnnihilator_of_ring G (ZMod.natCast_self 2)) hq
    exact ModuleCat.isZero_iff_subsingleton.mpr (EndpointOrthogonality.geometricModuleDerivedSections G q).addCommGroupIsoToAddEquiv.injective.subsingleton
  let edge := ((Functor.rightDerivedIsoOfNatIso cf (2+r)).app F).symm ≪≫ fourierCompositeTopOfBounds D (Γ S) F 2 r z rel
  exact (EndpointOrthogonality.geometricModuleDerivedSections F _).addCommGroupIsoToAddEquiv.symm.trans
    (((forget₂ M AddCommGrpCat.{0}).mapIso edge).addCommGroupIsoToAddEquiv.trans (EndpointOrthogonality.geometricModuleDerivedSections _ 2).addCommGroupIsoToAddEquiv)

/-- The generic permutation sheaf of one irreducible finite curve gives just
one binary top class. Ramification and the sheaf over the complementary points
of the proper base curve do not enter the calculation. -/
theorem fourierPencilTopOfFiniteCurve {X S U C : Scheme.{0}} [IrreducibleSpace S] [IrreducibleSpace C] [Nonempty U]
    (c : S ⟶ Spec (.of K)) [IsProper c] (dim : topologicalKrullDim S ≤ 1) (v : C ⟶ S) [IsFinite v]
    (dimC : topologicalKrullDim C = 1) (u : U ⟶ S) [IsOpenImmersion u] (f : X ⟶ S)
    (F : Sheaf X.smallEtaleTopology M) (r : ℕ) (rel : ∀ q, r < q → IsZero (((push f F₂).rightDerived q).obj F))
    (res : (arithmeticPullback u M).obj (((push f F₂).rightDerived r).obj F) ≅
      (arithmeticPullback u M).obj ((push v F₂).obj (L C))) :
    Nonempty (Sheaf.H.{0} (underlyingAbelian F) (2+r) ≃+ F₂) := by
  obtain ⟨generic⟩ := fourierProperTopOfGenericIso u c 0 (by simpa using dim) _ _ res
  let finite := finiteDirectImageCohomology v (finite_coverLiftNeighborhoods v) (underlyingAbelian (L C)) 2
  obtain ⟨degree⟩ := fourierIrreducibleProperCurveTop (v ≫ c) dimC
  exact ⟨(fourierPencilTopDirectImage c dim f F r rel).trans (generic.trans (finite.trans degree))⟩

end DimensionGrowth
