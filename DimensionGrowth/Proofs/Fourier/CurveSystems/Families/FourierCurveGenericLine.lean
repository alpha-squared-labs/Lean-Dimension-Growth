/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinaryFieldLine
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierPencilGenericStalk
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveGenericComparison
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtalePermutationScalarSections

/-! Cohomology of a binary line at the geometric generic point of an integral curve. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
local notation "M" => ModuleCat.{0} (ZMod 2)
local notation "N" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation:max "L" X:arg => (constantSheaf (Scheme.smallEtaleTopology X) M).obj (N)
variable {C : Scheme.{0}} [IsIntegral C]
local notation "η" => genericPoint C
local notation "κ" => C.residueField (η)
local notation "s" => geometricPoint (η)
local notation "Φ" => Scheme.pointSmallEtale (s)

/-- The direct image of the constant binary line from the generic point has
a one-dimensional geometric generic stalk, including on nonnormal bases. -/
def fourierGenericPointPushLine (C : Scheme.{0}) [IsIntegral C] :
    (Scheme.pointSmallEtale (geometricPoint (genericPoint C))).sheafFiber.obj
      ((push (C.fromSpecResidueField (genericPoint C)) (ZMod 2)).obj (L (Spec (C.residueField (genericPoint C))))) ≅ N := by
  let j := C.fromSpecResidueField (genericPoint C)
  let k := C.residueField (genericPoint C)
  let E := SeparableClosure k
  let t := Spec.algebraMap E (AlgebraicClosure E) ≫ geometricPoint (genericPoint C)
  let a := Spec.algebraMap E (AlgebraicClosure E) ≫ Spec.algebraMap k E
  have fac : a ≫ j = t := Category.assoc _ _ _
  let p := pullback.snd j t
  have : IsSplitEpi p := ⟨⟨pullback.lift a (𝟙 _) (fac.trans (Category.id_comp _).symm),pullback.lift_snd _ _ _⟩⟩
  have : Mono p := inferInstanceAs (Mono (pullback.snd j t))
  have : IsIso p := isIso_of_mono_of_isSplitEpi p
  let W := pullback j t
  have : IrreducibleSpace W := (asIso p).hom.homeomorph.irreducibleSpace_iff.mpr inferInstance
  let B := baseObject W
  have : IrreducibleSpace B.left := inferInstanceAs (IrreducibleSpace W)
  let v := (toSheafify W.smallEtaleTopology ((Functor.const _).obj (N))).app (op B)
  have inj : Function.Injective v := Presheaf.injective_app_of_isLocallyInjective_const W.smallEtaleTopology _
    ((bot_not_cover_iff B).mpr inferInstance)
  let sec := LinearEquiv.ofBijective v.hom ⟨inj,constantSection_surjective_of_irreducible (N) B⟩
  let term : IsTerminal B := IsTerminal.ofUniqueHom (fun _ ↦ toBase _) (fun _ h ↦ eq_toBase h)
  let h0 : Sheaf.H.{0} (underlyingAbelian (L W)) 0 ≃+ ZMod 2 := (Sheaf.H.equiv₀.{0} (underlyingAbelian (L W)) term).trans sec.symm.toAddEquiv
  let π := pullback.fst j t
  let coeff := arithmeticPullbackConstant M π (N)
  let H := sheafCompose W.smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} W.smallEtaleTopology 0
  let P := (Scheme.pointSmallEtale (geometricPoint (genericPoint C))).sheafFiber (A := M)
  let zero := P.mapIso ((push j (ZMod 2)).rightDerivedZeroIsoSelf.app (L (Spec k))).symm
  exact fourierBinaryModuleIsoOfAddEquiv (zero.toLinearEquiv.toAddEquiv.trans
    ((fourierGenericPencilStalk j (L (Spec k)) 0).trans ((H.mapIso coeff).addCommGroupIsoToAddEquiv.trans h0)))

/-- A sheaf with binary geometric generic stalk maps to the direct image of
the constant generic line. Its map on that stalk is an isomorphism. -/
theorem fourierCurve_genericLineMap (F : Sheaf C.smallEtaleTopology M)
    (rank : (Φ).sheafFiber.obj F ≅ N) :
    ∃ u : F ⟶ (push (C.fromSpecResidueField (η)) (ZMod 2)).obj (L (Spec (κ))),
      IsIso ((Φ).sheafFiber.map u) := by
  let j := C.fromSpecResidueField (η)
  let t := Spec.algebraMap (κ) (SeparableClosure (κ))
  let D := arithmeticPullback j M
  let e := arithmeticPullbackStalk j M t
  let a := fourierBinaryFieldLine (κ) (D.obj F) ((e.app F) ≪≫ rank)
  let adj := (etaleBaseChange j).sheafAdjunctionContinuous M C.smallEtaleTopology (Spec (κ)).smallEtaleTopology
  let u := (adj.homEquiv F (L (Spec (κ)))) a.hom
  have fac : D.map u ≫ adj.counit.app (L (Spec (κ))) = a.hom :=
    (adj.homEquiv_counit _ _ u).symm.trans ((adj.homEquiv _ _).symm_apply_apply _)
  have : Mono (D.map u) := mono_of_mono_fac fac
  let P := (Scheme.pointSmallEtale t).sheafFiber (A := M)
  have h : Arrow.mk (P.map (D.map u)) ≅ Arrow.mk ((Φ).sheafFiber.map u) :=
    Arrow.isoMk (e.app F) (e.app _) (e.hom.naturality u).symm
  have : Mono ((Φ).sheafFiber.map u) := ((MorphismProperty.monomorphisms M).arrow_mk_iso_iff h).mp
    (inferInstanceAs (Mono (P.map (D.map u))))
  exact ⟨u,fourierBinaryLine_isoOfMono _ rank (fourierGenericPointPushLine C)⟩

/-- On a proper integral geometric curve, degree two of any binary module
sheaf with one-dimensional geometric generic stalk is itself a binary line. -/
theorem fourierCurveH2OfGenericLine {k : Type} [Field k] [IsAlgClosed k] [NeZero (2 : k)]
    (p : C ⟶ Spec (.of k)) [IsProper p] (dim : topologicalKrullDim C = 1)
    (F : Sheaf C.smallEtaleTopology M) (rank : (Φ).sheafFiber.obj F ≅ N) :
    Nonempty (Sheaf.H.{0} (underlyingAbelian F) 2 ≃+ ZMod 2) := by
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace p
  let A := forget₂ M AddCommGrpCat.{0}
  let U := sheafCompose C.smallEtaleTopology A
  let T := (push (C.fromSpecResidueField (η)) (ZMod 2)).obj (L (Spec (κ)))
  have compare (G : Sheaf C.smallEtaleTopology M) (r : (Φ).sheafFiber.obj G ≅ N) :
      Nonempty (Sheaf.H.{0} (underlyingAbelian G) 2 ≃+ Sheaf.H.{0} (underlyingAbelian T) 2) := by
    obtain ⟨u,hu⟩ := fourierCurve_genericLineMap G r
    have iso := ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso ((Φ).sheafFiberCompIso A)).app (Arrow.mk u))).mpr
      (inferInstanceAs (IsIso (A.map ((Φ).sheafFiber.map u))))
    exact ⟨AddEquiv.ofBijective (Sheaf.H.map.{0} (U.map u) 2)
      (fourierCurve_genericIso_cohomology p dim.le (U.map u) iso 0)⟩
  obtain ⟨a⟩ := compare F rank
  obtain ⟨b⟩ := compare (L C) ((Φ).sheafFiberConstantSheafIso (N))
  obtain ⟨degree⟩ := fourierIrreducibleProperCurveTop p dim
  exact ⟨a.trans (b.symm.trans degree)⟩

end DimensionGrowth
