/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinaryLocalSystem
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinarySurfaceLeray
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricModuleFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyCycles
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveCompactHigher
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactConstantCoefficients

/-! Reduction of the binary Ext group on an actual compactified surface to
relative curve cohomology. The geometric top fibres need only be calculated
over a cofinite open of the base curve. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
namespace DimensionGrowth
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "F₂" => ZMod 2
local notation "M" => ModuleCat.{0} F₂
local notation "A" => AddCommGrpCat.{0}
local notation:max "Γ" V:arg => (sheafSections (Scheme.smallEtaleTopology V) M).obj (op (baseObject V))
local notation:max "L" V:arg => (constantSheaf (Scheme.smallEtaleTopology V) M).obj (ModuleCat.of F₂ F₂)

/-- A generically rank-one binary local system on a proper curve has ordinary
degree-two cohomology of order two. Its stalks at the finitely many excluded
points are arbitrary. -/
theorem fourierBinaryCurveTopOfGenericRank {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    {U C : Scheme.{0}} (u : U ⟶ C) [IsOpenImmersion u] (c : C ⟶ Spec (.of K)) [IsProper c]
    [SmoothOfRelativeDimension 1 (u ≫ c)] [NoetherianSpace U] [IrreducibleSpace U]
    [Finite {x : C // x ∉ Set.range u}] (F : Sheaf C.smallEtaleTopology M)
    {P : ObjectProperty M} (loc : ((etaleModuleOpenRestriction u F₂).obj F).IsLocallyConstantIn U.smallEtaleTopology P)
    (stalk : ∀ x : U, Nonempty ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj
      ((etaleModuleOpenRestriction u F₂).obj F) ≅ ModuleCat.of F₂ F₂)) :
    Nonempty (Sheaf.H.{0} (underlyingAbelian F) 2 ≃+ F₂) := by
  let J : CompactificationOf (Over.mk (u ≫ c)) :=
    ⟨StructuredArrow.mk (Y := Over.mk c) (Over.homMk (U := Over.mk (u ≫ c)) u rfl),
      inferInstanceAs (IsOpenImmersion u),inferInstanceAs (IsProper c)⟩
  let H := extensionByZero u F₂ ⋙ sheafCompose C.smallEtaleTopology (forget₂ M A) ⋙ Sheaf.functorH.{0} C.smallEtaleTopology 2
  let e := H.mapIso (fourierBinaryOrientationOfStalks _ loc stalk)
  obtain ⟨degree⟩ := fourierStacksExtTopDegree_one K U (u ≫ c) J 1
  exact ⟨(cofiniteOpen_compactModuleEquiv u c F 0).symm.trans (e.addCommGroupIsoToAddEquiv.trans
    ((fourierStacksConstantCompactEquiv u F₂ 2).trans ((fourierStacksConstantCompactExtEquiv u F₂ 2).trans degree)))⟩

/-- On the same open curve, a constant binary coefficient has no
cohomology above degree two. The boundary stalks again play no role. -/
theorem fourierBinaryCurveHigherOfGenericRank {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    {U C : Scheme.{0}} (u : U ⟶ C) [IsOpenImmersion u] (c : C ⟶ Spec (.of K)) [IsProper c]
    [SmoothOfRelativeDimension 1 (u ≫ c)] [NoetherianSpace U] [IrreducibleSpace U]
    [Finite {x : C // x ∉ Set.range u}] (F : Sheaf C.smallEtaleTopology M)
    (orient : (etaleModuleOpenRestriction u F₂).obj F ≅ L U) (d : ℕ) :
    Subsingleton (Sheaf.H.{0} (underlyingAbelian F) (d+3)) := by
  have h := fourierCurve_compactConstantHigher (u ≫ c) u c rfl 1 d
  let H := extensionByZero u F₂ ⋙ sheafCompose C.smallEtaleTopology (forget₂ M A) ⋙ Sheaf.functorH.{0} C.smallEtaleTopology (d+3)
  let e := (cofiniteOpen_compactModuleEquiv u c F (d+1)).symm.trans (H.mapIso orient).addCommGroupIsoToAddEquiv
  exact ⟨fun x y ↦ e.injective (h.elim _ _)⟩

/-- Leray on the given compactification, read in the genuine module Ext
over its small étale site. -/
def fourierBinaryCompactExtOfRelativeCurve {W X C : Scheme.{0}} (j : W ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ C) (base : ∀ q ≤ 1, ∀ t ∈ ({4,5} : Set ℕ), Subsingleton (Sheaf.H.{0} (underlyingAbelian
      (((EtaleBaseChange.push f F₂).rightDerived q).obj ((extensionByZero j F₂).obj (L W)))) (t-q)))
    (relative : ∀ q, 2<q → IsZero (((EtaleBaseChange.push f F₂).rightDerived q).obj
      ((extensionByZero j F₂).obj (L W)))) :
    fourierStacksConstantCompactExt j F₂ 4 ≃+ Sheaf.H.{0} (underlyingAbelian
      (((EtaleBaseChange.push f F₂).rightDerived 2).obj ((extensionByZero j F₂).obj (L W)))) 2 := by
  let D := EtaleBaseChange.push f F₂
  let J := (extensionByZero j F₂).obj (L W)
  have := EtaleNearbyCycles.pullback_finiteLimits (R:=F₂) f
  have : D.PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((etaleBaseChange f).sheafAdjunctionContinuous M C.smallEtaleTopology X.smallEtaleTopology)
  let e : (etaleBaseChange f).obj (baseObject C) ≅ baseObject X :=
    MorphismProperty.Over.isoMk (asIso (pullback.snd (𝟙 C) f)) (Category.comp_id _)
  let cf : D ⋙ Γ C ≅ Γ X := (sheafSections X.smallEtaleTopology M).mapIso e.op.symm
  have zero (q : ℕ) (hq : q≤1) (t : ℕ) (ht : t ∈ ({4,5} : Set ℕ)) :
      IsZero (((Γ C).rightDerived (t-q)).obj ((D.rightDerived q).obj J)) := by
    let := base q hq t ht
    exact ModuleCat.isZero_iff_subsingleton.mpr
      (EndpointOrthogonality.geometricModuleDerivedSections ((D.rightDerived q).obj J) (t-q)).addCommGroupIsoToAddEquiv.injective.subsingleton
  let edge := ((Functor.rightDerivedIsoOfNatIso cf 4).app J).symm ≪≫
    fourierCompositeTopOfRelativeCurveOfWindow D (Γ C) J 2 zero relative
  let ab := (forget₂ M A).mapIso edge
  exact (fourierStacksConstantCompactExtEquiv j F₂ 4).symm.trans ((fourierStacksConstantCompactEquiv j F₂ 4).symm.trans
    ((EndpointOrthogonality.geometricModuleDerivedSections J 4).addCommGroupIsoToAddEquiv.symm.trans
      (ab.addCommGroupIsoToAddEquiv.trans (EndpointOrthogonality.geometricModuleDerivedSections _ 2).addCommGroupIsoToAddEquiv)))

/-- Relative curve criterion for the original Ext group on the given model.
The generic lower direct images may be zero or constant binary lines (as for
an affine or projective line fibre). All three sheaves are unrestricted over
the exceptional closed points of the base. -/
theorem fourierSurfaceBinaryTop_of_genericLineFibres {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    {W X U C : Scheme.{0}} (j : W ⟶ X) [IsOpenImmersion j] (f : X ⟶ C)
    (u : U ⟶ C) [IsOpenImmersion u] (c : C ⟶ Spec (.of K)) [IsProper c]
    [SmoothOfRelativeDimension 1 (u ≫ c)] [NoetherianSpace U] [IrreducibleSpace U]
    [Finite {x : C // x ∉ Set.range u}]
    (relative : ∀ q, 2<q → IsZero (((EtaleBaseChange.push f F₂).rightDerived q).obj
      ((extensionByZero j F₂).obj (L W))))
    (low : ∀ q ≤ 1, let F := ((EtaleBaseChange.push f F₂).rightDerived q).obj ((extensionByZero j F₂).obj (L W))
      IsZero ((etaleModuleOpenRestriction u F₂).obj F) ∨ Nonempty ((etaleModuleOpenRestriction u F₂).obj F ≅ L U))
    {P : ObjectProperty M} (loc : let F := ((EtaleBaseChange.push f F₂).rightDerived 2).obj ((extensionByZero j F₂).obj (L W))
      ((etaleModuleOpenRestriction u F₂).obj F).IsLocallyConstantIn U.smallEtaleTopology P)
    (stalk : ∀ x : U, Nonempty ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj
      ((etaleModuleOpenRestriction u F₂).obj (((EtaleBaseChange.push f F₂).rightDerived 2).obj
        ((extensionByZero j F₂).obj (L W)))) ≅ ModuleCat.of F₂ F₂)) :
    Nonempty (fourierStacksConstantCompactExt j F₂ 4 ≃+ F₂) := by
  let F (q : ℕ) := ((EtaleBaseChange.push f F₂).rightDerived q).obj ((extensionByZero j F₂).obj (L W))
  have van (q : ℕ) (hq : q≤1) (d : ℕ) : Subsingleton (Sheaf.H.{0} (underlyingAbelian (F q)) (d+3)) := by
    rcases (show IsZero ((etaleModuleOpenRestriction u F₂).obj (F q)) ∨
        Nonempty ((etaleModuleOpenRestriction u F₂).obj (F q) ≅ L U) from low q hq) with zero | ⟨one⟩
    · have : (extensionByZero u F₂).IsLeftAdjoint := (extensionByZeroAdjunction u).isLeftAdjoint
      have : PreservesBinaryBiproducts (extensionByZero u F₂) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
      have : (extensionByZero u F₂).Additive := Functor.additive_of_preservesBinaryBiproducts _
      let z := (extensionByZero u F₂).map_isZero zero
      let az := (sheafCompose C.smallEtaleTopology (forget₂ M A)).map_isZero z
      have : Subsingleton (compactCohomology u ((etaleModuleOpenRestriction u F₂).obj (F q)) (d+3)) :=
        AddCommGrpCat.subsingleton_of_isZero ((Abelian.extFunctorObj.{0} _ (d+3)).map_isZero az)
      exact (cofiniteOpen_compactModuleEquiv u c (F q) (d+1)).symm.injective.subsingleton
    · exact fourierBinaryCurveHigherOfGenericRank u c (F q) one.some d
  have edge := fourierBinaryCompactExtOfRelativeCurve j f (fun q hq t ht ↦ by
    obtain ⟨d,hd⟩ : ∃ d, t-q=d+3 := ⟨t-q-3,by rcases ht with rfl | rfl <;> omega⟩
    rw [hd]
    exact van q hq d) relative
  exact (fourierBinaryCurveTopOfGenericRank u c (F 2) loc stalk).map edge.trans

end DimensionGrowth
