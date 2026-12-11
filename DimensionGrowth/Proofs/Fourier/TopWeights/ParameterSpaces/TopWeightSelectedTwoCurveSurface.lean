/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedTwoCurveComposite
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedSurfaceBoundary
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedDimensionProperty
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightSignedInnerModels
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightSignedTwoCurveComposite

/-! A surface with a smooth affine two-curve factorization has realizable
compact rows on its whole decided affine source, including the complement
of the saturated open chosen by the first compact direct image. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius Topology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier KummerSign DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace qsNoetherian
attribute [local irreducible] characterOrder characterCoefficientField

variable {k K R A : Type} [Field k] [Fintype k] [Field K] [Fintype K] [CommRing R] [Nontrivial R] [Algebra k R]
    [CommRing A] [Algebra k A] [IsDomain A] [IsNormal (Spec (.of A))] [IsNoetherianRing A]
    (φ : R →ₐ[k] A) (r u : R) (unit : IsUnit u) (two : IsUnit (2:R)) (et : Algebra.Etale R (Cover u))
    (C : OpenClosedCut (Spec (.of R))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
    (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A))) {M S : B.Scheme}
    [IsIntegral M.obj] [IsNormal M.obj] [IsAffine M.obj] [IsIntegral S.obj] [IsNormal S.obj] [IsAffine S.obj]
    (p : B.obj (Spec (.of A)) hA ⟶ M) (h : M ⟶ S)
    [SmoothOfRelativeDimension 1 (B.inclusion.map h)]
    (f : S.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f]
local notation "v" => Spec.map (CommRingCat.ofHom φ.toRingHom)
local notation "O" => ↥(characterOrder ι ψ)
local notation "D" => selectedOrderDiagram r u C ι ψ et
local notation "pull" z:arg => etaleModuleInverseImage.{0,0} (O) (z)
local notation "gm" z:arg => B.inclusion.map (z)

include unit two odd in
/-- An inner smooth family of relative dimension d and an outer affine
curve yield compact realizability in dimension d+1 on a decided chart, for the prescribed compactification. -/
theorem selectedOrderRows_innerOuterCurve (d : ℕ) [SmoothOfRelativeDimension d (gm p)]
    (lower : SelectedRowsInDimension r u et C ι ψ K d)
    (tests : ∀ U∈C.opens, (∀ x, (v) x∈U) ∨ (∀ x, (v) x∉U))
    (J : CompactificationOf (Over.mk (gm p ≫ gm h))) :
    denseCompactOrderRows ι ψ f (gm p ≫ gm h) J ((D) ⋙ pull (v)) := by
  let X := Spec (.of A)
  have : IsIntegral X := (affine_isIntegral_iff (.of A)).mpr inferInstance
  have : IsIntegral (Spec (.of A)) := ‹IsIntegral X›
  have : IrreducibleSpace (B.inclusion.obj (B.obj (Spec (.of A)) hA)) := inferInstanceAs (IrreducibleSpace (Spec (.of A)))
  have : Nonempty (B.inclusion.obj (B.obj (Spec (.of A)) hA)) := inferInstanceAs (Nonempty (Spec (.of A)))
  have : IsAffine (B.inclusion.obj M) := ‹IsAffine M.obj›
  have : IsAffine (B.inclusion.obj S) := ‹IsAffine S.obj›
  have : Smooth (gm p) := SmoothOfRelativeDimension.smooth d _
  have : Smooth (gm h) := SmoothOfRelativeDimension.smooth 1 _
  have : IsNoetherian S.obj := by have := LocallyOfFiniteType.isLocallyNoetherian f; exact ⟨⟩
  have : IsLocallyNoetherian M.obj := LocallyOfFiniteType.isLocallyNoetherian (gm h ≫ f)
  have : IsNoetherian M.obj := ⟨⟩
  have : IsAffineHom (gm p) := inferInstanceAs (IsAffineHom (show Spec (.of A) ⟶ M.obj from gm p))
  have : IsAffineHom (gm h) := inferInstanceAs (IsAffineHom (show M.obj ⟶ S.obj from gm h))
  have : QuasiCompact f := quasiCompact_of_compactSpace _
  have : IsSeparated f := inferInstance
  have twoA : IsUnit (2:A) := by simpa only [map_ofNat] using two.map φ
  let et' := (cover_finiteEtale (φ u) (unit.map φ) twoA).1
  let x := geometricPointAt X (genericPoint X)
  let ell := ringChar K
  have : Fact ell.Prime := ⟨CharP.char_is_prime K ell⟩
  obtain ⟨n,_,card⟩ := FiniteField.card K ell
  have away : 2 ≠ ell := by
    let a : K →+* A := (Spec.preimage (gm p ≫ gm h ≫ f)).hom
    let := a.toAlgebra
    exact fun eq ↦ odd ((Algebra.ringChar_eq k A).trans ((Algebra.ringChar_eq K A).symm.trans eq.symm))
  let L : CompactificationOf (Over.mk (gm p)) := Classical.choice IsCofiltered.nonempty
  let fM := gm h ≫ f
  have : LocallyOfFiniteType fM := locallyOfFiniteType_comp (gm h) f
  have : QuasiCompact fM := quasiCompact_of_compactSpace _
  have : IsSeparated fM := inferInstanceAs (IsSeparated (gm h ≫ f))
  have innerDim := topologicalKrullDim_fiber_le_of_smoothOfRelativeDimension d (gm p) (genericPoint M.obj)
  have innerRows := lower (X:=Spec (.of A)) (S:=M.obj) fM (v) (gm p) L innerDim
  rcases selectedOrderDiagram_decidedTower φ.toRingHom φ.commutes r u (φ r) (φ u) rfl rfl et et' C ι ψ odd tests with ⟨_,⟨cmp⟩⟩ | ⟨_,erased⟩
  case inr =>
    refine ⟨⊤,isAffineOpen_top S.obj,Set.univ_nonempty,?_⟩
    intro ir y i
    apply zeroCharacterTower_realizable ι ψ isGeometricallyUnibranch_of_isNormal y ((⊤ : S.obj.Opens).ι ≫ f)
    exact fun t ↦ (pull (⊤ : S.obj.Opens).ι).map_isZero ((lowerShriekHomology (O) (gm p ≫ gm h) J i).map_isZero (((evaluation _ _).obj t).map_isZero erased))
  have signed := denseCompactOrderRows_of_iso (S:=M.obj) ι ψ fM (gm p) L cmp innerRows
  have stable := signedInnerRows_stableModelsOnOpen ι ψ (φ r) (φ u) (unit.map φ) twoA et' x B hA M p L fM odd ell n card away signed
  have total := signedOuterCurveComposite_of_stableRows ι ψ (φ r) (φ u) (unit.map φ) twoA et' x B hA M p L fM odd ell n card away S f stable
  obtain ⟨V₀,⟨w,mem⟩,good⟩ := selectedOuterCurveComposite_of_signed φ ι ψ r u et et' C B hA M p fM odd tests S f total
  obtain ⟨V,va,wV,sub⟩ := exists_isAffineOpen_mem_and_subset mem
  have : Nonempty V.toScheme := ⟨⟨w,wV⟩⟩
  have : IsAffine V.toScheme := va
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have : IsNormal V.toScheme := isNormal_of_isOpenImmersion V.ι
  have : IsNoetherian V.toScheme := ⟨⟩
  let U := (gm p) ⁻¹ᵁ V
  have : IsNoetherian (B.inclusion.obj (B.obj X hA)) := inferInstanceAs (IsNoetherian (Spec (.of A)))
  have : TopologicalSpace.NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
  have : IsNoetherian U.toScheme := ⟨⟩
  let M' := B.obj V.toScheme (BigEtaleOver.contains_opens B M.property V)
  let Y := B.obj U.toScheme (BigEtaleOver.contains_opens B hA U)
  let j : M' ⟶ M := ObjectProperty.homMk V.ι
  let a : Y ⟶ B.obj X hA := ObjectProperty.homMk U.ι
  let q : Y ⟶ M' := ObjectProperty.homMk ((gm p) ∣_ V)
  let t : M' ⟶ S := j ≫ h
  have : IsNoetherian M'.obj := ‹IsNoetherian V.toScheme›
  have : IsNoetherian Y.obj := ‹IsNoetherian U.toScheme›
  have : IsOpenImmersion (gm j) := inferInstanceAs (IsOpenImmersion V.ι)
  have : IsAffine M'.obj := va
  have : IsAffineHom (gm q) := inferInstanceAs (IsAffineHom ((gm p) ∣_ V))
  have : LocallyOfFiniteType (gm q) := inferInstanceAs (LocallyOfFiniteType ((gm p) ∣_ V))
  have : IsAffineHom (gm t) := inferInstanceAs (IsAffineHom (show V.toScheme ⟶ S.obj from gm t))
  have : SmoothOfRelativeDimension 1 (gm t) := SmoothOfRelativeDimension.etale_comp 1 V.ι (gm h)
  have : Smooth (gm t) := SmoothOfRelativeDimension.smooth 1 _
  have : IrreducibleSpace M'.obj := inferInstanceAs (IrreducibleSpace V.toScheme)
  have inside : Set.range (gm j).base ⊆ (V₀ : Set M.obj) := by change Set.range V.ι.base ⊆ _; rw [V.range_ι]; exact sub
  have sq : IsPullback (gm a) (gm q) (gm p) (gm j) := (isPullback_morphismRestrict (gm p) V).flip
  have fac : gm q ≫ gm t=U.ι ≫ gm p ≫ gm h := by change ((gm p) ∣_ V) ≫ V.ι ≫ gm h = _; rw [morphismRestrict_ι_assoc]
  have chart (N : CompactificationOf (Over.mk (gm q ≫ gm t))) :
      denseCompactOrderRows ι ψ f (gm q ≫ gm t) N ((D) ⋙ pull (U.ι ≫ (v))) := by
    obtain ⟨O₀,⟨z,m⟩,rows⟩ := good M' Y j inside a q sq (show IsGeometricallyUnibranch M'.obj from
      @isGeometricallyUnibranch_of_isNormal V.toScheme inferInstance) t (by change V.ι ≫ gm h ≫ f = (V.ι ≫ gm h) ≫ f; rw [Category.assoc]) N
    obtain ⟨W,aff,zw,le⟩ := exists_isAffineOpen_mem_and_subset m
    refine ⟨W,aff,⟨z,zw⟩,?_⟩
    intro ir y i
    have ok := rows W le isGeometricallyUnibranch_of_isNormal y i
    let iso := Functor.associator (D) (pull (v)) (pull U.ι) ≪≫ Functor.isoWhiskerLeft (D) (etaleModuleInverseImageCompIso (O) U.ι (v)).symm
    exact finiteRealizable_of_iso ι ψ isGeometricallyUnibranch_of_isNormal y (W.ι ≫ f)
      (Functor.isoWhiskerRight (Functor.isoWhiskerRight iso (lowerShriekHomology (O) (gm q ≫ gm t) N i)) (pull W.ι)) ok.1 ok.2
  rw [fac] at chart
  have : IsIntegral (B.inclusion.obj M) := ‹IsIntegral M.obj›
  have dom : Dense (Set.range (gm p).base) := (gm p).isOpenMap.isOpen_range.dense (Set.range_nonempty _)
  obtain ⟨_,⟨w',rfl⟩,m⟩ := dom.exists_mem_open V.isOpen ⟨w,wV⟩
  have dU : Dense (Set.range U.ι.base) := by rw [U.range_ι]; exact U.isOpen.dense ⟨w',m⟩
  have : SmoothOfRelativeDimension (d+1) (gm p ≫ gm h) := smoothOfRelativeDimension_comp (n:=d) (m:=1) (gm p) (gm h)
  have dim := topologicalKrullDim_fiber_le_of_smoothOfRelativeDimension (d+1) (gm p ≫ gm h) (genericPoint S.obj)
  apply selectedOrderRows_of_denseOpenDimensionStep r u et C ι ψ f (v) (gm p ≫ gm h) J d U.ι
    (J.restrictOpen U.ι) dU dim _ (chart _)
  intro Z c _ _ low
  have : LocallyOfFiniteType c := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType c).mp inferInstance).2
  exact lower f (c ≫ (v)) (c ≫ gm p ≫ gm h) _ low

include unit two odd in
/-- Two smooth relative affine curves give the actual compact rows of the
decided affine surface, for the prescribed compactification. -/
theorem selectedOrderRows_twoCurveSurface [SmoothOfRelativeDimension 1 (gm p)]
    (tests : ∀ U∈C.opens, (∀ x, (v) x∈U) ∨ (∀ x, (v) x∉U))
    (J : CompactificationOf (Over.mk (gm p ≫ gm h))) :
    denseCompactOrderRows ι ψ f (gm p ≫ gm h) J ((D) ⋙ pull (v)) := by
  apply selectedOrderRows_innerOuterCurve φ r u unit two et C ι ψ odd B hA p h f 1 _ tests J
  exact selectedRowsInDimension_one r u unit two et C ι ψ odd

end DimensionGrowth.Deligne
