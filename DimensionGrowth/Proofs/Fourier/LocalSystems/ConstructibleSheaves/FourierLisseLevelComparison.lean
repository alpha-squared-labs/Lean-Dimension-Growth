/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierOrderLevelComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.SmallEtaleSitePresentation
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle
import Mathlib.RingTheory.Finiteness.Cardinality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.PurityComplexBaseChange

/-! Finite comparison sets when a finite-level candidate is a shift of a
finite local system on the original affine space. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.GroupCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 500000

/-- A morphism between finite local systems on a connected scheme is determined
by its map between the finite monodromy modules (Stacks, Tag 0DV5). -/
theorem finite_hom_of_lisseModules {X : Scheme.{0}} [ConnectedSpace X] (A : Type)
    [CommRing A] [Finite A] (F G : EtaleModules.{0,0} A X)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant A X.smallEtaleTopology F)
    (hG : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant A X.smallEtaleTopology G) :
    Finite (F ⟶ G) := by
  let B := BigEtaleSite.containing X
  let U := B.obj X (BigEtaleSite.contains_containing X)
  let x := GeometricPoint.ofPoint X (Classical.choice (ConnectedSpace.toNonempty (α := X)))
  let E := finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite B U x A
  let M := E.functor.obj ⟨F,hF⟩
  let N := E.functor.obj ⟨G,hG⟩
  let T := finiteTypeContinuousModuleι A (EtaleFundamentalGroup X x) ⋙ continuousModuleToModuleCat A _
  have : Module.Finite A (T.obj M) := M.property
  have : Module.Finite A (T.obj N) := N.property
  have := Module.finite_of_finite A (M := T.obj M)
  have := Module.finite_of_finite A (M := T.obj N)
  have : T.Faithful := by
    refine ⟨fun eq ↦ ?_⟩
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    exact Action.Hom.ext eq
  have : Finite (M ⟶ N) := Finite.of_injective (fun f : M ⟶ N ↦ (⇑(T.map f) : T.obj M → T.obj N))
    (fun _ _ eq ↦ T.map_injective (ModuleCat.hom_ext (LinearMap.ext (congrFun eq))))
  let D : ObjectProperty (EtaleModules.{0,0} A X) := Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant A X.smallEtaleTopology
  let F' : D.FullSubcategory := ⟨F,hF⟩
  let G' : D.FullSubcategory := ⟨G,hG⟩
  exact Finite.of_injective (fun f : F ⟶ G ↦ E.functor.map (ObjectProperty.homMk f : F' ⟶ G') : _ → (M ⟶ N))
    (fun _ _ eq ↦ congrArg (fun h : F' ⟶ G' ↦ h.hom) (E.functor.map_injective eq))

private theorem finite_iso_of_finiteEnd {C : Type*} [Category* C] (Y Z : C)
    [Finite (Y ⟶ Y)] : Finite (Y ≅ Z) := by
  classical
  by_cases nz : Nonempty (Y ≅ Z)
  · have : Finite (Y ⟶ Z) := Finite.of_equiv _ (Iso.homCongr (Iso.refl Y) nz.some)
    exact Finite.of_injective Iso.hom (fun _ _ h ↦ Iso.ext h)
  · let : IsEmpty (Y ≅ Z) := ⟨fun i ↦ nz ⟨i⟩⟩
    infer_instance

private theorem finiteEnd_of_single {X : Scheme.{0}} (A : Type) [CommRing A]
    (Y : DerivedCategory.Plus (EtaleModules.{0,0} A X)) (i : ℤ) (F : EtaleModules.{0,0} A X)
    (hF : Finite (F ⟶ F)) (e : Y ≅ (DerivedCategory.Plus.singleFunctor _ i).obj F) :
    Finite (Y ⟶ Y) := by
  let S := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} A X) i
  have : Finite (S.obj F ⟶ S.obj F) := Finite.of_surjective S.map S.map_surjective
  exact Finite.of_equiv _ (Iso.homCongr e e).symm

/-- For a shifted finite lisse sheaf, all its isomorphisms with any fixed
complex form a finite set, even before a particular identification is chosen. -/
theorem finite_iso_of_singleLisse {X : Scheme.{0}} [ConnectedSpace X] (A : Type)
    [CommRing A] [Finite A] (Y Z : DerivedCategory.Plus (EtaleModules.{0,0} A X))
    (i : ℤ) (F : EtaleModules.{0,0} A X)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant A X.smallEtaleTopology F)
    (e : Y ≅ (DerivedCategory.Plus.singleFunctor _ i).obj F) : Finite (Y ≅ Z) := by
  have := finiteEnd_of_single A Y i F (finite_hom_of_lisseModules A F F hF hF) e
  exact finite_iso_of_finiteEnd Y Z

/-- A complex concentrated in one degree, with that sheaf the ordinary
direct image of a finite local system on a connected open. This includes
the usual shifted middle extensions on smooth curves. -/
@[expose] def IsSingleOpenLisseImage {X : Scheme.{0}} (A : Type) [CommRing A]
    (Y : DerivedCategory.Plus (EtaleModules.{0,0} A X)) : Prop :=
  ∃ (U : Scheme.{0}) (_ : ConnectedSpace U) (j : U ⟶ X) (_ : IsOpenImmersion j)
    (i : ℤ) (F : EtaleModules.{0,0} A U),
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant A U.smallEtaleTopology F ∧
    Nonempty (Y ≅ (DerivedCategory.Plus.singleFunctor _ i).obj ((etaleModuleDirectImage.{0,0} A j).obj F))

/-- The endomorphisms of a shifted ordinary direct image from a connected
open inject into endomorphisms of the finite monodromy module. -/
theorem finiteEnd_of_singleOpenLisse {X : Scheme.{0}} (A : Type) [CommRing A] [Finite A]
    (Y : DerivedCategory.Plus (EtaleModules.{0,0} A X)) (model : IsSingleOpenLisseImage A Y) :
    Finite (Y ⟶ Y) := by
  obtain ⟨U,connected,j,op,i,F,loc,⟨e⟩⟩ := model
  let D := etaleModuleDirectImage.{0,0} A j
  have := finite_hom_of_lisseModules A F F loc loc
  exact finiteEnd_of_single A Y i _ (Finite.of_surjective D.map
    (etaleModuleDirectImageFullyFaithfulOfMono.{0,0} A j).map_surjective) e

variable (k : Type) [Field k] [Fintype k] (m : ℕ) (B : BigEtaleSite.{0})
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "P" => boundedUniversalOrderSystems k m ι ψ
local notation "A" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "Q" => (binaryDenominators (P).FullSubcategory).Q
local notation "T" n:arg => boundedConstructibleVectorTransform k m (A n)
  (originalOrderCharacter ι ψ n) B (fourierOriginLift k) j
local notation "S" => sharedRationalOrderEquivalence m ι ψ nt

/-- For a bounded universal candidate whose levels are shifted finite local
systems, independent comparisons at every level suffice for the shared
rational Fourier comparison, without a Hom-finiteness assumption. -/
theorem nonempty_commonOrderFourierIso_of_lisseLevels (X Y : (P).FullSubcategory)
    (lisse : ∀ n, ∃ (i : ℤ) (F : EtaleModules.{0,0} (A n) (V)),
      Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (A n) (V).smallEtaleTopology F ∧
      Nonempty ((Y.obj.level n).obj ≅ (DerivedCategory.Plus.singleFunctor _ i).obj F))
    (compare : ∀ n, Nonempty (Y.obj.level n ≅ (T n).obj (X.obj.level n))) :
    Nonempty ((S).functor.obj ((Q).obj Y) ≅
      (commonOrderFourierEquivalence k m ι B j ψ odd nt).functor.obj ((S).functor.obj ((Q).obj X))) := by
  apply nonempty_commonOrderFourierIso_of_finiteLevels k m B ι ψ j odd nt X Y _ compare
  intro n
  obtain ⟨i,F,hF,⟨e⟩⟩ := lisse n
  let I := (vectorBoundedConstructible k m (A n)).ι
  have : Finite (I.obj (Y.obj.level n) ≅ I.obj ((T n).obj (X.obj.level n))) :=
    finite_iso_of_singleLisse (A n) _ _ i F hF e
  apply Finite.of_injective (fun z : Y.obj.level n ≅ (T n).obj (X.obj.level n) ↦ I.mapIso z)
  intro a b eq
  exact Iso.ext (I.map_injective (congrArg Iso.hom eq))

/-- The same rational comparison allows boundary monodromy. At each
precision either the input lattice or the proposed output lattice may
be the shift of an ordinary direct image from a connected open. -/
theorem nonempty_commonOrderFourierIso_of_openLisseLevels (X Y : (P).FullSubcategory)
    (model : ∀ n, IsSingleOpenLisseImage (A n) (X.obj.level n).obj ∨
      IsSingleOpenLisseImage (A n) (Y.obj.level n).obj)
    (compare : ∀ n, Nonempty (Y.obj.level n ≅ (T n).obj (X.obj.level n))) :
    Nonempty ((S).functor.obj ((Q).obj Y) ≅
      (commonOrderFourierEquivalence k m ι B j ψ odd nt).functor.obj ((S).functor.obj ((Q).obj X))) := by
  apply nonempty_commonOrderFourierIso_of_finiteLevels k m B ι ψ j odd nt X Y _ compare
  intro n
  let C := vectorBoundedConstructible k m (A n)
  have finiteEnd (V' : C.FullSubcategory) (h : IsSingleOpenLisseImage (A n) V'.obj) :
      Finite (V' ⟶ V') := by
    have : Finite (C.ι.obj V' ⟶ C.ι.obj V') := finiteEnd_of_singleOpenLisse (A n) V'.obj h
    exact Finite.of_injective C.ι.map C.ι.map_injective
  have : Finite (Y.obj.level n ⟶ Y.obj.level n) := by
    rcases model n with xin | yout
    · have := finiteEnd (X.obj.level n) xin
      have := originalOrderVectorTransform_isEquivalence k m B j ι ψ odd nt n
      have : Finite ((T n).obj (X.obj.level n) ⟶ (T n).obj (X.obj.level n)) :=
        Finite.of_surjective (T n).map (T n).map_surjective
      exact Finite.of_equiv _ (Iso.homCongr (compare n).some (compare n).some).symm
    · exact finiteEnd _ yout
  exact finite_iso_of_finiteEnd _ _

end DimensionGrowth.Fourier
