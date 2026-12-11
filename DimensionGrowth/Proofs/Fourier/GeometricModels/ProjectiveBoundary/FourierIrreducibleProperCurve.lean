/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricCurveFibre
public import StacksFrontier.AlgebraicGeometry.FibreDimension.IntegralReduction

/-! The ordinary binary top class of a proper irreducible curve over an
algebraically closed field, and the resulting stalk for proper families. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
attribute [local instance] geometricGerm_henselian

local notation "F₂" => ZMod 2
local notation "B" => ModuleCat.{0} F₂
local notation "N" => ModuleCat.of F₂ F₂
local notation:max "L" Z:arg => (constantSheaf (Scheme.smallEtaleTopology Z) B).obj (N)
variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]

private theorem integralCurveTop {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ Spec (.of K)) [IsProper p]
    (dim : topologicalKrullDim X = 1) : Nonempty (fourierOrdinaryConstantBinary X 2 ≃+ F₂) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨W,intW,aff,i,oi,_,g,_,π,_,et,baseEq⟩ := fourierIntegral_finiteEtaleAffineChart p 1 (by simpa using dim)
  let A := MvPolynomial (Fin 1) K
  let R := Localization.Away g
  let v := Spec.algebraMap A R
  let t := Spec.algebraMap K A
  have : IsOpenImmersion v := IsOpenImmersion.of_isLocalization g
  have : SmoothOfRelativeDimension 1 t := phaseProjection_polynomialSmooth K 1
  have comp {Y Z : Scheme} (a : Y ⟶ Z) (b : Z ⟶ Spec (.of K)) [SmoothOfRelativeDimension 0 a]
      [SmoothOfRelativeDimension 1 b] : SmoothOfRelativeDimension 1 (a ≫ b) :=
    inferInstanceAs (SmoothOfRelativeDimension (0+1) (a ≫ b))
  have eq : v ≫ t = Spec.algebraMap K R := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact (IsScalarTower.algebraMap_apply K A R x).symm
  have : SmoothOfRelativeDimension 1 (Spec.algebraMap K R) := eq ▸ comp v t
  have : SmoothOfRelativeDimension 1 (i ≫ p) := baseEq ▸ comp π (Spec.algebraMap K R)
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian p }
  have : TopologicalSpace.NoetherianSpace W := i.isOpenEmbedding.isInducing.noetherianSpace
  let h : Over.mk (i ≫ p) ⟶ Over.mk p := Over.homMk i rfl
  let J : CompactificationOf (Over.mk (i ≫ p)) := ⟨StructuredArrow.mk h,oi,inferInstanceAs (IsProper p)⟩
  obtain ⟨u⟩ := fourierCompactTop_eq_properOrdinary i p 0 (by simpa using dim.le)
  obtain ⟨v⟩ := fourierStacksExtTopDegree_one K W (i ≫ p) J 1
  exact ⟨u.symm.trans v⟩

/-- Ordinary degree two of any irreducible proper one-dimensional scheme over
an algebraically closed field of characteristic different from two. Singularities
and nilpotents are allowed. -/
theorem fourierIrreducibleProperCurveTop {X : Scheme.{0}} [IrreducibleSpace X]
    (p : X ⟶ Spec (.of K)) [IsProper p] (dim : topologicalKrullDim X = 1) :
    Nonempty (fourierOrdinaryConstantBinary X 2 ≃+ F₂) := by
  let i := X.reductionι
  have : UniversalHomeomorphism i := inferInstanceAs (UniversalHomeomorphism X.nilradical.subschemeι)
  obtain ⟨e⟩ := integralCurveTop (i ≫ p) (((Scheme.isHomeomorph_reductionι X).topologicalKrullDim_eq).trans dim)
  let H := sheafCompose X.reduction.smallEtaleTopology (forget₂ B AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} X.reduction.smallEtaleTopology 2
  exact ⟨(fourierModuleCohomologyUniversalHomeomorphism i (L X) 2).trans
    ((H.mapIso (arithmeticPullbackConstant B i (N))).addCommGroupIsoToAddEquiv.trans e)⟩

/-- For the ordinary constant sheaf, a single irreducible one-dimensional geometric
fibre gives a binary line in the second direct image at that point. -/
theorem fourierIrreducibleCurveSecondStalk {k : Type} [Field k] [NeZero (2 : k)]
    {X S : Scheme.{0}} (p : S ⟶ Spec (.of k)) (f : X ⟶ S) [IsProper f] (U V : X.Opens)
    [IsAffineHom (U.ι ≫ f)] [IsAffineHom (V.ι ≫ f)] (cover : U ⊔ V = ⊤)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    [IrreducibleSpace (pullback f (fourierGermAlgebraicPoint s) : Scheme.{0})]
    (dim : topologicalKrullDim (pullback f (fourierGermAlgebraicPoint s) : Scheme.{0}) = 1) :
    Nonempty ((Scheme.pointSmallEtale s).sheafFiber.obj (((push f F₂).rightDerived 2).obj (L X)) ≅ N) := by
  let t := fourierGermAlgebraicPoint s
  let κ := IsLocalRing.ResidueField (etaleCartierRingGerm s)
  let E := AlgebraicClosure κ
  have : NeZero (2 : E) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (Spec.preimage (t ≫ p)).hom).mpr (NeZero.ne (2 : k))⟩
  have : IsProper (pullback.snd f t) := MorphismProperty.pullback_snd _ _ ‹IsProper f›
  obtain ⟨degree⟩ := fourierIrreducibleProperCurveTop (pullback.snd f t) dim
  let H := sheafCompose (pullback f t).smallEtaleTopology (forget₂ B AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} (pullback f t).smallEtaleTopology 2
  let a := fourierTwoRelativeAffineGeometricStalk s f U V cover 2 (L X) (coefficientAnnihilator_of_ring _ (ZMod.natCast_self 2)) 2
  let e := a.trans ((H.mapIso (arithmeticPullbackConstant B (pullback.fst f t) (N))).addCommGroupIsoToAddEquiv.trans degree)
  let l : ((Scheme.pointSmallEtale s).sheafFiber (A := B)).obj (((push f F₂).rightDerived 2).obj (L X)) ≃ₗ[F₂] F₂ :=
    { __ := e, map_smul' := ZMod.map_smul e.toAddMonoidHom }
  exact ⟨l.toModuleIso⟩

/-- The point over the algebraic closure of the strict local residue field
factors through every pointed étale neighbourhood. -/
theorem fourierGermAlgebraicPoint_factors {A S : Scheme.{0}} (a : A ⟶ S) [Etale a]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ A) :
    ∃ v, v ≫ a = fourierGermAlgebraicPoint (s ≫ a) := by
  let q := s ≫ a
  let Φ := Scheme.pointSmallEtale q
  let V := Scheme.Etale.mk a
  let d := Functor.elementsMk Φ.fiber V (Over.homMk s rfl)
  let i : CostructuredArrow (chartInclusion q) d := Classical.arbitrary _
  let b := (chartOverCone q).π.app i.left
  let h := b.left ≫ i.hom.hom.left
  have eq : h ≫ a = (chartOverCone q).pt.hom := (Category.assoc _ _ _).trans
    ((congrArg (b.left ≫ ·) (MorphismProperty.Over.w i.hom.hom)).trans (Over.w b))
  let R := etaleCartierRingGerm q
  let κ := IsLocalRing.ResidueField R
  exact ⟨Spec.algebraMap κ (AlgebraicClosure κ) ≫ Stacks.EtaleCohomology.residueFieldPoint R ≫ h, by
    simp only [Category.assoc,eq]; rfl⟩

end DimensionGrowth
