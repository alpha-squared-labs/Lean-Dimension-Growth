/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierCubeBaseChange
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteCubePencil

/-! The binary top group of a full-dimensional irreducible scheme finite
over a product of projective lines, including inseparable covers. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
local notation "M" => ModuleCat.{0} (ZMod 2)
local notation "N" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation:max "L" X:arg => (constantSheaf (Scheme.smallEtaleTopology X) M).obj (N)

/-- Over an algebraically closed field of characteristic different from two,
any full-dimensional irreducible finite cover of the product of d lines has
ordinary degree 2d cohomology isomorphic to the binary line, for every positive d. -/
theorem fourierFiniteCube_top (n : ℕ) :
    ∀ (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] (X : Scheme.{0}) [IrreducibleSpace X]
      (h : X ⟶ (fourierGluedCube K (n+1)).Xbar) [IsFinite h], topologicalKrullDim X = (n+1 : ℕ) →
      Nonempty (fourierOrdinaryConstantBinary X (2*(n+1)) ≃+ ZMod 2) := by
  induction n with
  | zero =>
    intro K _ _ _ X _ h _ dim
    exact fourierIrreducibleProperCurveTop (h ≫ (fourierGluedCube K 1).p) (by simpa using dim)
  | succ e ih =>
    intro K _ _ _ X _ h _ dim
    let i := X.reductionι
    have : UniversalHomeomorphism i := inferInstanceAs (UniversalHomeomorphism X.nilradical.subschemeι)
    have dimR := (Scheme.isHomeomorph_reductionι X).topologicalKrullDim_eq.trans dim
    let P := fourierGluedCube K (e+1)
    let b := projectiveLine K ↘ Spec (.of K)
    have : IsProper b := projectiveLine_isProper_inst K
    have : Nonempty P.Xbar := Nonempty.map P.j inferInstance
    have : Surjective P.p := ⟨fun z ↦ ⟨Classical.arbitrary P.Xbar,Subsingleton.elim _ z⟩⟩
    have : Surjective (i ≫ h) := fourierGluedCube_finiteSurjective K (e+1+1) _ dimR
    let u := (i ≫ h) ≫ (pullbackSymmetry P.p b).hom
    let a := pullback.fst b P.p
    let f := u ≫ a
    have : IsFinite u := inferInstanceAs (IsFinite ((i ≫ h) ≫ (pullbackSymmetry P.p b).hom))
    have : Surjective u := inferInstanceAs (Surjective ((i ≫ h) ≫ (pullbackSymmetry P.p b).hom))
    have : IsProper f := inferInstanceAs (IsProper (u ≫ a))
    have : Surjective f := inferInstanceAs (Surjective (u ≫ a))
    have : IsDominant f := inferInstance
    obtain ⟨Y,C,_,_,_,_,ν,_,_,v,_,_,g,_,_,_,fac,dimC,dimY,fibres,_,⟨cmp⟩⟩ := fourierSteinPencilModel f (e+1) dimR
    let c := v ≫ b
    let E := SeparableClosure (C.residueField (genericPoint C))
    let T := AlgebraicClosure E
    let t := Spec.algebraMap E T ≫ geometricPoint (genericPoint C)
    let emb := (Spec.preimage (t ≫ c)).hom
    have : NeZero (2 : T) := ⟨by simpa only [map_ofNat] using (map_ne_zero emb).mpr (NeZero.ne (2 : K))⟩
    have : IrreducibleSpace (pullback g t : Scheme.{0}) := fourierSteinPencil_genericFibre g
    have overline : g ≫ v = (ν ≫ u) ≫ a := fac.trans (Category.assoc _ _ _).symm
    obtain ⟨j,fin⟩ := fourierFiniteCube_fieldFibre (e+1) b v g (ν ≫ u) overline t
    have generic := ih T (pullback g t) j (fourierPencil_genericDimension c g (e+1) dimY dimC)
    have rel := (FourierBinaryRelativeDimension (2*(e+1))).universally_le _
      (fourierFiniteCubePencil_dimension K (e+1) b v g (ν ≫ u) overline)
    obtain ⟨total⟩ := fourierPencilTop_of_closedStalks c g (e+1) dimC (fibres t)
      (fun x _ q high ↦ (Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.map_isZero (rel (L Y) q high)) generic
    let H := sheafCompose X.reduction.smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙
      Sheaf.functorH.{0} X.reduction.smallEtaleTopology (2*(e+1+1))
    exact ⟨(fourierModuleCohomologyUniversalHomeomorphism i (L X) _).trans
      ((H.mapIso (arithmeticPullbackConstant M i (N))).addCommGroupIsoToAddEquiv.trans (cmp.trans total))⟩

variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]

/-- Every integral proper variety of positive dimension contains a dense affine open
whose compact cohomology in a finite coordinate compactification has one binary top class. -/
theorem fourierProper_sharedOpenWithBinaryTop {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ Spec (.of K))
    [IsProper p] (e : ℕ) (dim : topologicalKrullDim X = (e+1 : ℕ)) :
    ∃ (W Z : Scheme.{0}) (_ : IsIntegral W) (_ : IsAffine W) (_ : IsIntegral Z)
      (u : W ⟶ X) (_ : IsOpenImmersion u) (i : W ⟶ Z) (_ : IsOpenImmersion i)
      (h : Z ⟶ (fourierGluedCube K (e+1)).Xbar) (_ : IsFinite h),
      DenseRange u ∧ DenseRange i ∧ i ≫ h ≫ (fourierGluedCube K (e+1)).p = u ≫ p ∧
      Nonempty (fourierStacksConstantCompactExt i (ZMod 2) (2*(e+1)) ≃+ ZMod 2) := by
  obtain ⟨W,Z,_,_,_,u,_,i,_,h,_,du,di,dz,fac⟩ := fourierProper_finiteCubeSharedOpen p (e+1) dim
  obtain ⟨compact⟩ := fourierCompactTop_eq_properOrdinary i (h ≫ (fourierGluedCube K (e+1)).p) e dz.le
  obtain ⟨top⟩ := fourierFiniteCube_top e K Z h dz
  exact ⟨W,Z,‹_›,‹_›,‹_›,u,‹_›,i,‹_›,h,‹_›,du,di,fac,⟨compact.trans top⟩⟩

/-- A proper birational modification of a finite coordinate model retains
its binary top class whenever two opens affine over the model cover the source. -/
theorem fourierTwoChartFiniteCube_top (e : ℕ) {Y Z : Scheme.{0}} [IsIntegral Y] [IsIntegral Z]
    (h : Z ⟶ (fourierGluedCube K (e+1)).Xbar) [IsFinite h] (dim : topologicalKrullDim Z = (e+1 : ℕ))
    (f : Y ⟶ Z) [IsProper f] (bir : IsBirational f) (U V : Y.Opens)
    [IsAffineHom (U.ι ≫ f)] [IsAffineHom (V.ι ≫ f)] (cover : U ⊔ V = ⊤) :
    Nonempty (fourierOrdinaryConstantBinary Y (2*(e+1)) ≃+ ZMod 2) := by
  obtain ⟨changeModel⟩ := fourierTwoChartBirational_top (h ≫ (fourierGluedCube K (e+1)).p) f bir U V cover e dim.le
  obtain ⟨top⟩ := fourierFiniteCube_top e K Z h dim
  exact ⟨changeModel.symm.trans top⟩

end DimensionGrowth
