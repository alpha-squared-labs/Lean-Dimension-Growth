/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierRelativeCurveTop

/-! Geometric fibres of a proper morphism with two relative affine charts,
including the binary second direct image for smooth irreducible curve fibres. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange EtaleSiteComparison Stacks.EtaleCohomology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
attribute [local instance] geometricGerm_henselian geometricGerm_residue_isSepClosed

variable {Λ : Type} [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ
local notation:max "liftAb" X:arg => sheafCompose (Scheme.smallEtaleTopology X) AddCommGrpCat.uliftFunctor.{1,0}

/-- Topological invariance in the small universe, with the original
module coefficient transported by arithmetic pullback. -/
def fourierModuleCohomologyUniversalHomeomorphism {Y Z : Scheme.{0}} (v : Y ⟶ Z) [UniversalHomeomorphism v]
    (F : Sheaf Z.smallEtaleTopology M) (q : ℕ) : Sheaf.H.{0} (underlyingAbelian F) q ≃+
      Sheaf.H.{0} (underlyingAbelian ((arithmeticPullback v M).obj F)) q := by
  let H := (liftAb Z).obj (underlyingAbelian F)
  let G := (arithmeticPullback v M).obj F
  let e := (arithmeticPullbackStacksIso v AddCommGrpCat.{1}).symm.app H ≪≫
    (coefficientLiftArithmeticPullback v).app (underlyingAbelian F) ≪≫
    (liftAb Y).mapIso ((arithmeticPullbackForget (R := Λ) v).app F)
  let r := AddEquiv.ofBijective (etaleCohomologyRestrictionMap.{0,0,1} v H q)
    (etaleCohomologyRestrictionMap_bijective_of_universalHomeomorphism v H q)
  exact (smallEtaleClassLift (underlyingAbelian F) q).trans (r.trans
    (((Sheaf.functorH.{1,1,0,1} Y.smallEtaleTopology q).mapIso e).addCommGroupIsoToAddEquiv.trans
      (smallEtaleClassLift (underlyingAbelian G) q).symm))

variable {S X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
local notation "Rₛ" => etaleCartierRingGerm s
local notation "κₛ" => IsLocalRing.ResidueField (Rₛ)

/-- Algebraic closure of the strict local residue field at the chosen geometric point. -/
abbrev fourierGermAlgebraicPoint : Spec (.of (AlgebraicClosure (κₛ))) ⟶ S :=
  Spec.algebraMap (κₛ) (AlgebraicClosure (κₛ)) ≫ residueFieldPoint (Rₛ) ≫ (chartOverCone s).pt.hom

/-- The stalk is the ordinary cohomology of the geometric fibre over the algebraic
closure of the strict local residue field. This holds in every degree for any
fixed positive annihilator, without a perfectness hypothesis on the residue field. -/
def fourierTwoRelativeAffineGeometricStalk (f : X ⟶ S) [IsProper f] (U V : X.Opens)
    [IsAffineHom (U.ι ≫ f)] [IsAffineHom (V.ι ≫ f)] (cover : U ⊔ V = ⊤)
    (m : ℕ) [NeZero m] (F : Sheaf X.smallEtaleTopology M) (ann : m • 𝟙 F = 0) (q : ℕ) :
    ↑((Scheme.pointSmallEtale s).sheafFiber.obj (((push f Λ).rightDerived q).obj F)) ≃+
      Sheaf.H.{0} (underlyingAbelian ((arithmeticPullback (pullback.fst f (fourierGermAlgebraicPoint s)) M).obj F)) q := by
  let b := (chartOverCone s).pt.hom
  let p := pullback.fst b f
  let w := pullback.snd b f
  let i := closedFibreInclusion (Rₛ) p
  let π := closedFibreProjection (Rₛ) p
  let g := Spec.algebraMap (κₛ) (AlgebraicClosure (κₛ))
  let v := pullback.fst π g
  have closed := (isPullback_closedFibre (Rₛ) p).paste_horiz (IsPullback.of_hasPullback b f).flip
  have square := (IsPullback.of_hasPullback π g).paste_horiz closed
  let t := fourierGermAlgebraicPoint s
  let h : pullback f t ⟶ closedFibre (Rₛ) p := square.isoPullback.inv ≫ v
  have fac : h ≫ (i ≫ w) = pullback.fst f t := by
    exact (Category.assoc _ _ _).trans square.isoPullback_inv_fst
  have : UniversalHomeomorphism v := ⟨MorphismProperty.pullback_fst _ _
    (universalHomeomorphism_specMap_algebraMap (κₛ) (AlgebraicClosure (κₛ))).universally_isHomeomorph⟩
  have : UniversalHomeomorphism h := universalHomeomorphism_comp _ _ (universalHomeomorphism_of_isIso _) ‹UniversalHomeomorphism v›
  have cov : w ⁻¹ᵁ U ⊔ w ⁻¹ᵁ V = ⊤ := by
    change w ⁻¹ᵁ (U ⊔ V) = ⊤
    rw [cover]
    rfl
  let c := fourierTwoAffineProperStalk s f _ _ cov (fourierRelativeAffineOpen_preimage f b U)
    (fourierRelativeAffineOpen_preimage f b V) m F ann q
  let d := fourierModuleCohomologyUniversalHomeomorphism h ((arithmeticPullback (i ≫ w) M).obj F) q
  let H := sheafCompose (pullback f t).smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} (pullback f t).smallEtaleTopology q
  let e := ((arithmeticPullbackComp M h (i ≫ w)).app F).symm ≪≫
    eqToIso (congrArg (fun v ↦ (arithmeticPullback v M).obj F) fac)
  exact c.trans (d.trans (H.mapIso e).addCommGroupIsoToAddEquiv)

local notation "F₂" => ZMod 2
local notation "B" => ModuleCat.{0} F₂
local notation:max "L" Z:arg => (constantSheaf (Scheme.smallEtaleTopology Z) B).obj (ModuleCat.of F₂ F₂)

variable {k : Type} [Field k] [NeZero (2 : k)]
    {W : Scheme.{0}} (r : W ⟶ S) [SmoothOfRelativeDimension 1 r] [GeometricallyIrreducible r]
    (T : TauCeti.Compactification r)
local notation "E" => (extensionByZero T.j F₂).obj (L W)
local notation "D₂" => ((push T.p F₂).rightDerived 2).obj (E)

/-- An additive identification of a binary module with the scalar field is linear. -/
def fourierBinaryModuleIsoOfAddEquiv {V : B} (e : V ≃+ F₂) : V ≅ ModuleCat.of F₂ F₂ :=
  (show V ≃ₗ[F₂] F₂ from { __ := e, map_smul' := ZMod.map_smul e.toAddMonoidHom }).toModuleIso

/-- For a smooth family of geometrically irreducible curves, every geometric
stalk of the compactified second direct image of the constant binary line has
rank one if the compactification admits two relatively affine charts. -/
def fourierSmoothCurveSecondStalk (base : S ⟶ Spec (.of k)) (U V : T.Xbar.Opens) [IsAffineHom (U.ι ≫ T.p)] [IsAffineHom (V.ι ≫ T.p)]
    (cover : U ⊔ V = ⊤) : (Scheme.pointSmallEtale s).sheafFiber.obj (D₂) ≅ ModuleCat.of F₂ F₂ := by
  let t := fourierGermAlgebraicPoint s
  let K := AlgebraicClosure (κₛ)
  have : NeZero (2 : K) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (Spec.preimage (t ≫ base)).hom).mpr (NeZero.ne (2 : k))⟩
  let N := T.baseChange t
  have : IrreducibleSpace (pullback r t : Scheme.{0}) :=
    GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _ (.of_hasPullback _ _)
  have : CompactSpace N.Xbar := QuasiCompact.compactSpace_of_compactSpace N.p
  have : IsNoetherian N.Xbar := { __ := LocallyOfFiniteType.isLocallyNoetherian N.p }
  have : TopologicalSpace.NoetherianSpace (pullback r t : Scheme.{0}) := N.j.isOpenEmbedding.isInducing.noetherianSpace
  let degree : fourierStacksConstantCompact N.j F₂ 2 ≃+ F₂ := ((fourierStacksTopDegree_iff_ext K 1).mpr (fourierStacksExtTopDegree_one K) _ (pullback.snd r t) N 1).some
  let a := (extensionByZeroArithmeticIso (T.isPullback_baseChange t) F₂).app (L W) ≪≫
    (extensionByZero N.j F₂).mapIso (arithmeticPullbackConstant B (pullback.fst r t) (ModuleCat.of F₂ F₂))
  let H := sheafCompose (pullback T.p t).smallEtaleTopology (forget₂ B AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} (pullback T.p t).smallEtaleTopology 2
  let cmp := fourierTwoRelativeAffineGeometricStalk s T.p U V cover 2 (E)
    (coefficientAnnihilator_of_ring (E) (ZMod.natCast_self 2)) 2
  let e : ↑(((Scheme.pointSmallEtale s).sheafFiber (A := B)).obj (D₂)) ≃+ F₂ := cmp.trans ((H.mapIso a).addCommGroupIsoToAddEquiv.trans
    ((fourierStacksConstantCompactEquiv N.j F₂ 2).trans degree))
  exact fourierBinaryModuleIsoOfAddEquiv e

/-- On any open where the second image is locally constant, its orientation is
canonical up to the unique automorphism of the binary line. -/
def fourierSmoothCurveSecondOrientation (base : S ⟶ Spec (.of k)) {A : Scheme.{0}} (j : A ⟶ S) [IsOpenImmersion j]
    (U V : T.Xbar.Opens) [IsAffineHom (U.ι ≫ T.p)] [IsAffineHom (V.ι ≫ T.p)] (cover : U ⊔ V = ⊤)
    {P : ObjectProperty B} (loc : ((arithmeticPullback j B).obj (D₂)).IsLocallyConstantIn A.smallEtaleTopology P) :
    (arithmeticPullback j B).obj (D₂) ≅ L A := by
  apply fourierBinaryOrientationOfStalks _ loc
  intro x
  let s := geometricPoint x
  exact ⟨(arithmeticPullbackStalk j B s).app (D₂) ≪≫ fourierSmoothCurveSecondStalk (s ≫ j) r T base U V cover⟩

end DimensionGrowth
