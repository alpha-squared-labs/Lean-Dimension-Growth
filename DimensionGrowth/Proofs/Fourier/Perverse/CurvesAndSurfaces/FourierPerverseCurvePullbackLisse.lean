/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.CurvesAndSurfaces.FourierPerverseCurvePullbackModel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.GaloisTrivializationInverseImage
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-! Finite trivializations of curve-parameter local systems over an arbitrary
open of the smooth parameter space, allowing additional boundary components. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private theorem parameterOpenLift {T U W Y Cb : Scheme.{0}} (v : T ⟶ U) (j : U ⟶ Cb)
    [IsOpenImmersion j] (w : W ⟶ U) (i : W ⟶ Y) [IsOpenImmersion i] (φ : Y ⟶ Cb)
    (fac : w ≫ j = i ≫ φ) :
    ∃ a : pullback v w ⟶ pullback (v ≫ j) φ, IsOpenImmersion a ∧
      a ≫ pullback.snd (v ≫ j) φ = pullback.snd v w ≫ i := by
  have sq : IsPullback (pullback.fst v w) (pullback.snd v w) (v ≫ j) (i ≫ φ) := by
    rw [←fac]
    exact IsPullback.of_isLimit (pullbackIsPullbackOfCompMono v w j)
  let e := sq.isoPullback ≪≫ (pullbackLeftPullbackSndIso (v ≫ j) φ i).symm
  let a := e.hom ≫ pullback.fst (pullback.snd (v ≫ j) φ) i
  refine ⟨a,inferInstanceAs (IsOpenImmersion (e.hom ≫ pullback.fst _ i)),?_⟩
  simp only [a,e,Iso.trans_hom,Iso.symm_hom,Category.assoc,pullback.condition,
    pullbackLeftPullbackSndIso_inv_snd_snd_assoc,sq.isoPullback_hom_snd_assoc]

local notation "I" Λ:arg f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "CS" Λ:arg X:arg => constantSheaf (Scheme.smallEtaleTopology X) (ModuleCat.{1} Λ)

variable (k : Type) [Field k] [IsAlgClosed k] {U Cb : Scheme.{0}}
    (p : Cb ⟶ Spec (.of k)) [IsProper p] (j : U ⟶ Cb) [IsOpenImmersion j]
    [IsCurve k (j ≫ p)] [Smooth (j ≫ p)] (Λ : Type) [CommRing Λ]
include p j

/-- A local system pulled back from an open smooth curve admits a connected
finite étale trivialization with a smooth finite model over the whole parameter space.
The chosen open of that space need only map into the curve open. -/
theorem curveParameter_smoothTrivializingModel {Y W : Scheme.{0}} [IsNoetherian Y]
    (φ : Y ⟶ Cb) [Smooth φ] (i : W ⟶ Y) [IsOpenImmersion i] [ConnectedSpace W]
    (w : W ⟶ U) (fac : w ≫ j = i ≫ φ) (L : EtaleModules.{0,0} Λ U)
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ U.smallEtaleTopology L) :
    ∃ (S Z : Scheme.{0}) (v : S ⟶ W) (t : S ⟶ Z) (f : Z ⟶ Y)
      (q : Z ⟶ Spec (.of k)) (n : ℕ) (M : ModuleCat.{1} Λ),
      IsFinite v ∧ Etale v ∧ Surjective v ∧ Nonempty S ∧ IsOpenImmersion t ∧ IsFinite f ∧
      IsIntegral Z ∧ SmoothOfRelativeDimension n q ∧ v ≫ i = t ≫ f ∧ Module.Finite Λ M ∧
        Nonempty ((I Λ v).obj ((I Λ w).obj L) ≅ (CS Λ S).obj M) := by
  have : IsIntegral U := (inferInstance : IsCurve k (j ≫ p)).toIsVariety.toIsIntegral
  have : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal U := isNormal_of_smooth (j ≫ p)
  let x := GeometricPoint.ofPoint U (genericPoint U)
  obtain ⟨A,M,fg,⟨e⟩⟩ := trivializedByPointedGaloisCovers (isGeometricallyUnibranch_of_isNormal (X:=U)) x Λ L loc
  let E := A.obj
  have conn : ConnectedSpace E.left := A.connectedSpace
  have : Nonempty E.left := conn.toNonempty
  have : Surjective E.hom := ⟨surjective_hom_of_finiteEtaleOver E⟩
  let T := pullback E.hom w
  let d := pullback.snd E.hom w
  have : Surjective d := inferInstanceAs (Surjective (pullback.snd E.hom w))
  have : IsLocallyNoetherian Y := IsNoetherian.toIsLocallyNoetherian
  have : IsLocallyNoetherian W := isLocallyNoetherian_of_isOpenImmersion i
  have : TopologicalSpace.NoetherianSpace W := i.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have : IsLocallyNoetherian (T : Scheme) := LocallyOfFiniteType.isLocallyNoetherian d
  have : CompactSpace T.carrier := QuasiCompact.compactSpace_of_compactSpace d
  have : IsNoetherian T := ⟨⟩
  have : Nonempty W := ConnectedSpace.toNonempty
  let z := Classical.choose (d.surjective (Classical.arbitrary W))
  let c : _root_.ConnectedComponents T := z
  let O := T.connectedComponentOpens c
  have : IsClosedImmersion O.ι := ⟨⟨O.ι.isOpenEmbedding.isEmbedding,by
    rw [O.range_ι]; exact T.isClosed_connectedComponentOpens c⟩⟩
  have co : (O : Set T) = connectedComponent z := by
    rw [show O = T.connectedComponentOpens c from rfl,T.coe_connectedComponentOpens]
    exact connectedComponents_preimage_singleton
  have : ConnectedSpace O.toScheme := isConnected_iff_connectedSpace.mp (co ▸ isConnected_connectedComponent)
  have : Nonempty O.toScheme := ConnectedSpace.toNonempty
  let v := O.ι ≫ d
  have : IsFinite v := inferInstanceAs (IsFinite (O.ι ≫ pullback.snd E.hom w))
  have : Etale v := inferInstanceAs (Etale (O.ι ≫ pullback.snd E.hom w))
  have : UniversallyOpen v := UniversallyOpen.of_flat v
  have sur : Surjective v := ⟨by
    rw [←Set.range_eq_univ]
    exact IsClopen.eq_univ ⟨v.isClosedMap.isClosed_range,v.isOpenMap.isOpen_range⟩ (Set.range_nonempty _)⟩
  obtain ⟨a,oa,ha⟩ := parameterOpenLift E.hom j w i φ fac
  obtain ⟨Z,t,f,q,n,ot,ff,iz,sm,base⟩ := exists_curvePullback_finiteModel k p j E φ (O.ι ≫ a)
  let b := O.ι ≫ pullback.fst E.hom w
  have pr : v ≫ w = b ≫ E.hom := by simp only [v,d,b,Category.assoc,pullback.condition]
  have ep := etaleModuleInverseImageIsoConstantOfOverPullback ((finiteEtaleToEtale U).obj E) Λ L M e
  refine ⟨_,Z,v,t,f,q,n,M,inferInstance,inferInstance,sur,inferInstance,ot,ff,iz,sm,?_,fg,⟨?_⟩⟩
  · simp only [base,Category.assoc,ha,v,d]
  · exact ((etaleModuleInverseImageCompIso.{0,0} Λ v w).app L).symm ≪≫
      eqToIso (congrArg (fun r ↦ (I Λ r).obj L) pr) ≪≫
      (etaleModuleInverseImageCompIso.{0,0} Λ b E.hom).app L ≪≫ (I Λ b).mapIso ep ≪≫
      (etaleModuleInverseImageConstantIso.{0,0} Λ b).app M

end DimensionGrowth.Fourier
