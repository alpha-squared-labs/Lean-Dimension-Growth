/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierNormalGenericFibre
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierIrreducibleProperCurve
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericStrictPoint
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension

/-! At the geometric generic point of an integral base the strict localization
is a field. This computes the ordinary stalk of a qcqs direct image on the
algebraically closed generic fibre, with no restriction on relative affine charts. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange Stacks.EtaleCohomology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
variable {C X : Scheme.{0}} [IsIntegral C]
local notation "η" => genericPoint C
local notation "κ" => C.residueField (η)
local notation "E" => SeparableClosure (κ)
local notation "L" => AlgebraicClosure (E)
local notation "s" => geometricPoint (η)
local notation "a" => Spec.algebraMap (E) (L)
local notation "t" => (a) ≫ (s)
variable {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R

/-- The geometric generic stalk in every degree for the actual small module
sheaf and its pullback to the algebraically closed generic fibre. -/
def fourierGenericPencilStalk (f : X ⟶ C) [QuasiCompact f] [QuasiSeparated f]
    (F : Sheaf X.smallEtaleTopology M) (q : ℕ) :
    ↑((Scheme.pointSmallEtale (s)).sheafFiber.obj (((push f R).rightDerived q).obj F)) ≃+
    Sheaf.H.{0} (underlyingAbelian ((arithmeticPullback (pullback.fst f (t)) M).obj F)) q := by
  let b := (chartOverCone (s)).pt.hom
  let w := pullback.snd b f
  let e := pullbackSymmetry f (s) ≪≫ (fourierGenericStrictFibreIso C f).symm
  have ew : e.hom ≫ w = pullback.fst f (s) := by
    change (_ ≫ (fourierGenericStrictFibreIso C f).inv) ≫ _ = _
    dsimp only [w,b]
    rw [Category.assoc, ← fourierGenericStrictFibreIso_over C f, Iso.inv_hom_id_assoc]
    simp
  let π := pullback.snd f (s)
  let v := pullback.fst π (a)
  let sq := (IsPullback.of_hasPullback π (a)).paste_horiz (IsPullback.of_hasPullback f (s))
  let u := sq.isoPullback.inv ≫ v
  have uw : u ≫ pullback.fst f (s) = pullback.fst f (t) :=
    (Category.assoc _ _ _).trans sq.isoPullback_inv_fst
  let h := u ≫ e.hom
  have hw : h ≫ w = pullback.fst f (t) := by rw [Category.assoc, ew, uw]
  have : UniversalHomeomorphism v := ⟨MorphismProperty.pullback_fst _ _
    (universalHomeomorphism_specMap_algebraMap (E) (L)).universally_isHomeomorph⟩
  have : UniversalHomeomorphism u := universalHomeomorphism_comp _ _ (universalHomeomorphism_of_isIso _) ‹UniversalHomeomorphism v›
  have : UniversalHomeomorphism h := universalHomeomorphism_comp _ _ ‹UniversalHomeomorphism u› (universalHomeomorphism_of_isIso _)
  let W := (arithmeticPullback w M).obj F
  let first := (strictFibre_qcqsHigherStalk (s) f F q).toLinearEquiv.toAddEquiv.trans
    (EndpointOrthogonality.geometricModuleDerivedSections W q).addCommGroupIsoToAddEquiv
  let H := sheafCompose (pullback f (t)).smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} (pullback f (t)).smallEtaleTopology q
  let coeff := ((arithmeticPullbackComp M h w).app F).symm ≪≫
    eqToIso (congrArg (fun v ↦ (arithmeticPullback v M).obj F) hw)
  exact first.trans ((fourierModuleCohomologyUniversalHomeomorphism h W q).trans (H.mapIso coeff).addCommGroupIsoToAddEquiv)

/-- On any proper pencil with generic fibre dimension at most e, the generic
stalk of a fixed binary-power direct image vanishes above 2e. -/
theorem fourierGenericPencilHigher {k : Type} [Field k] [NeZero (2 : k)] (p : C ⟶ Spec (.of k))
    (f : X ⟶ C) [IsProper f] (e : ℕ) (dim : topologicalKrullDim (pullback f (t) : Scheme.{0}) ≤ e)
    (n q : ℕ) (high : 2*e < q) (F : Sheaf X.smallEtaleTopology M) (ann : 2^n • 𝟙 F = 0) :
    IsZero ((Scheme.pointSmallEtale (s)).sheafFiber.obj (((push f R).rightDerived q).obj F)) := by
  have : NeZero (2 : L) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (Spec.preimage ((t) ≫ p)).hom).mpr (NeZero.ne (2 : k))⟩
  let g := pullback.snd f (t)
  have : IsProper g := MorphismProperty.pullback_snd _ _ ‹IsProper f›
  have : CompactSpace (pullback f (t) : Scheme.{0}) := QuasiCompact.compactSpace_of_compactSpace g
  let U := arithmeticPullback (pullback.fst f (t)) M
  have zero := fourierModuleCohomology_zero_of_annihilator (U.obj F) (fourierGeometricQcqsVanishing e g dim n)
    (coefficientAnnihilator_map U ann) (by omega : e+e < q)
  exact ModuleCat.isZero_iff_subsingleton.mpr (fourierGenericPencilStalk f F q).injective.subsingleton

/-- The algebraically closed generic fibre of a Stein pencil is irreducible. -/
theorem fourierSteinPencil_genericFibre [IsIntegral X] [IsNormal X] (f : X ⟶ C) [IsDominant f]
    [GeometricallyConnected f] : IrreducibleSpace (pullback f (t) : Scheme.{0}) := by
  let b := f.fiberToSpecResidueField (η)
  have : GeometricallyIrreducible b := fourierNormalFamily_genericIrreducible f
  let j := (a) ≫ Spec.algebraMap (κ) (E)
  have : IrreducibleSpace (pullback b j : Scheme.{0}) :=
    GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _ (.of_hasPullback b j)
  let sq := (IsPullback.of_hasPullback b j).paste_horiz (IsPullback.of_hasPullback f (C.fromSpecResidueField (η)))
  have eq : j ≫ C.fromSpecResidueField (η) = (t) := Category.assoc _ _ _
  rw [← eq]
  exact sq.isoPullback.hom.homeomorph.irreducibleSpace_iff.mp ‹_›

/-- For a dominant map of finite-type integral varieties to a curve,
the algebraically closed generic fibre has dimension exactly dim X minus one. -/
theorem fourierPencil_genericDimension {k : Type} [Field k] [IsIntegral X] (p : C ⟶ Spec (.of k))
    [LocallyOfFiniteType p] (f : X ⟶ C) [IsDominant f] [LocallyOfFiniteType f] (e : ℕ)
    (dimX : topologicalKrullDim X = (e+1 : ℕ)) (dimC : topologicalKrullDim C = 1) :
    topologicalKrullDim (pullback f (t) : Scheme.{0}) = e := by
  let J := Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure (Set.range f.base))
  have : Surjective J.subschemeι := ⟨Set.range_eq_univ.mp (by
    rw [Scheme.IdealSheafData.range_subschemeι,Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact f.denseRange.closure_range)⟩
  have dimJ := (topologicalKrullDim_eq_of_isIntegralHom_of_surjective J.subschemeι).trans dimC
  have dim := topologicalKrullDim_fiber_genericPoint_eq_imageClosure_sub k (f ≫ p) p f rfl
    (genericPoint X) (by simpa using genericPoint_spec X)
  change topologicalKrullDim (f.fiber (f (genericPoint X))) = (((topologicalKrullDim X).unbotD 0).toNat -
    ((topologicalKrullDim J.subscheme).unbotD 0).toNat : ℕ) at dim
  rw [map_genericPoint_of_isDominant,dimX,dimJ] at dim
  have castDim (n : ℕ) : ((n : WithBot ℕ∞).unbotD 0).toNat = n := by
    change (n : ℕ∞).toNat = n
    simp
  have ord : topologicalKrullDim (f.fiber (η)) = e := dim.trans (by
    rw [castDim (e+1)]
    simp)
  let b := f.fiberToSpecResidueField (η)
  let i := Spec.algebraMap (κ) (E)
  let j := (a) ≫ i
  have : IsIntegralHom i := IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have : IsIntegralHom (a) := IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have : Surjective i := ⟨fun z ↦ ⟨default,Subsingleton.elim _ z⟩⟩
  have : Surjective (a) := ⟨fun z ↦ ⟨default,Subsingleton.elim _ z⟩⟩
  have : IsIntegralHom (pullback.fst b j) := MorphismProperty.pullback_fst _ _ (inferInstanceAs (IsIntegralHom j))
  have : Surjective (pullback.fst b j) := MorphismProperty.pullback_fst _ _ (inferInstanceAs (Surjective j))
  let sq := (IsPullback.of_hasPullback b j).paste_horiz (IsPullback.of_hasPullback f (C.fromSpecResidueField (η)))
  have eq : j ≫ C.fromSpecResidueField (η) = (t) := Category.assoc _ _ _
  rw [← eq]
  exact (Scheme.homeoOfIso sq.isoPullback).isHomeomorph.topologicalKrullDim_eq.symm.trans
    ((topologicalKrullDim_eq_of_isIntegralHom_of_surjective (pullback.fst b j)).trans ord)

/-- For a one-dimensional generic fibre the second direct image has a single
binary generator at the geometric generic point. -/
theorem fourierSteinPencil_curveGenericSecond {k : Type} [Field k] [NeZero (2 : k)]
    [IsIntegral X] [IsNormal X] (p : C ⟶ Spec (.of k)) (f : X ⟶ C) [IsProper f] [IsDominant f] [GeometricallyConnected f]
    [LocallyOfFiniteType p] (dimX : topologicalKrullDim X = 2) (dimC : topologicalKrullDim C = 1) :
    let N := ModuleCat.of (ZMod 2) (ZMod 2)
    let F := (constantSheaf X.smallEtaleTopology (ModuleCat.{0} (ZMod 2))).obj N
    Nonempty ((Scheme.pointSmallEtale (s)).sheafFiber.obj (((push f (ZMod 2)).rightDerived 2).obj F) ≅ N) := by
  intro N F
  have : NeZero (2 : L) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (Spec.preimage ((t) ≫ p)).hom).mpr (NeZero.ne (2 : k))⟩
  have : IrreducibleSpace (pullback f (t) : Scheme.{0}) := fourierSteinPencil_genericFibre f
  have : IsProper (pullback.snd f (t)) := MorphismProperty.pullback_snd _ _ ‹IsProper f›
  have dim : topologicalKrullDim (pullback f (t) : Scheme.{0}) = 1 := fourierPencil_genericDimension p f 1 (by simpa using dimX) dimC
  obtain ⟨degree⟩ := fourierIrreducibleProperCurveTop (pullback.snd f (t)) dim
  let H := sheafCompose (pullback f (t)).smallEtaleTopology (forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} (pullback f (t)).smallEtaleTopology 2
  let e := (fourierGenericPencilStalk f F 2).trans
    ((H.mapIso (arithmeticPullbackConstant _ (pullback.fst f (t)) N)).addCommGroupIsoToAddEquiv.trans degree)
  exact ⟨fourierBinaryModuleIsoOfAddEquiv e⟩

end DimensionGrowth
