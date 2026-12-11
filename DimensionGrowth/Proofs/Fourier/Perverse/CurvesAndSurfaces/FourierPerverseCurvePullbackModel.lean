/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseThreeSpaceAlteration
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTameKernelGeometry
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.ConnectedRelativeDimension
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

/-! Smooth finite models for the pullbacks of ramified curve covers. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier
open EtaleCompactSections.ParameterProjectiveLine EllipticArtinSchreier
open Stacks.AlgebraicGeometry.ProjPolyChart Stacks.EtaleCohomology
attribute [local instance] MvPolynomial.gradedAlgebra moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable (k : Type) [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- A connected open in a smooth finite model lies in a single smooth integral
component, which is again finite over the original base. -/
theorem exists_integralComponent_finiteModel {S X Y : Scheme.{0}} [ConnectedSpace S]
    [IsNoetherian X] (s : S ⟶ X) [IsOpenImmersion s] (π : X ⟶ Y) [IsFinite π]
    (p : X ⟶ Spec (.of k)) [Smooth p] :
    ∃ (Z : Scheme.{0}) (t : S ⟶ Z) (f : Z ⟶ Y) (q : Z ⟶ Spec (.of k)) (n : ℕ),
      IsOpenImmersion t ∧ IsFinite f ∧ IsIntegral Z ∧ SmoothOfRelativeDimension n q ∧
      t ≫ f = s ≫ π := by
  have : Nonempty S := ConnectedSpace.toNonempty
  have : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian
  let x := s (Classical.arbitrary S)
  let c : _root_.ConnectedComponents X := x
  let O := X.connectedComponentOpens c
  have closed : IsClosedImmersion O.ι := ⟨⟨O.ι.isOpenEmbedding.isEmbedding,by
    rw [O.range_ι]; exact X.isClosed_connectedComponentOpens c⟩⟩
  have co : (O : Set X) = connectedComponent x := by
    rw [show O = X.connectedComponentOpens c from rfl,X.coe_connectedComponentOpens]
    exact connectedComponents_preimage_singleton
  have : ConnectedSpace O.toScheme := isConnected_iff_connectedSpace.mp (co ▸ isConnected_connectedComponent)
  have h : Set.range s.base ⊆ Set.range O.ι.base := by
    rw [O.range_ι,co]
    exact (isConnected_range s.continuous).subset_connectedComponent ⟨_,rfl⟩
  let t := IsOpenImmersion.lift O.ι s h
  have fac : t ≫ O.ι = s := IsOpenImmersion.lift_fac _ _ _
  have : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal X := isNormal_of_smooth p
  have : IsNormal O.toScheme := isNormal_of_smooth O.ι
  have : IsLocallyNoetherian O.toScheme := isLocallyNoetherian_of_isOpenImmersion O.ι
  have : IsIntegral O.toScheme := Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal
  obtain ⟨n,sm⟩ := exists_smoothOfRelativeDimension_of_connectedSpace (O.ι ≫ p)
  exact ⟨_,t,O.ι ≫ π,O.ι ≫ p,n,inferInstanceAs (IsOpenImmersion (IsOpenImmersion.lift O.ι s h)),
    inferInstance,inferInstance,sm,by rw [←Category.assoc,fac]⟩

variable {U Cb : Scheme.{0}} (p : Cb ⟶ Spec (.of k)) [IsProper p]
    (j : U ⟶ Cb) [IsOpenImmersion j] [IsCurve k (j ≫ p)] [Smooth (j ≫ p)]
    (E : FiniteEtaleOver U) [conn : ConnectedSpace E.left]

include p
/-- The finite cover may ramify arbitrarily at the missing parameter values.
After a smooth base change any connected open of the actual pullback admits
a finite smooth integral model over the entire base. -/
theorem exists_curvePullback_finiteModel {Y : Scheme.{0}} [IsNoetherian Y]
    (φ : Y ⟶ Cb) [Smooth φ]
    {S : Scheme.{0}} [ConnectedSpace S] (u : S ⟶ pullback (E.hom ≫ j) φ) [IsOpenImmersion u] :
    ∃ (Z : Scheme.{0}) (t : S ⟶ Z) (f : Z ⟶ Y) (q : Z ⟶ Spec (.of k)) (n : ℕ),
      IsOpenImmersion t ∧ IsFinite f ∧ IsIntegral Z ∧ SmoothOfRelativeDimension n q ∧
      t ≫ f = u ≫ pullback.snd (E.hom ≫ j) φ := by
  have : ConnectedSpace ((𝟭 Scheme).obj E.left) := conn
  obtain ⟨C⟩ := nonempty_coverCompactification k (j ≫ p) p j rfl E.hom
  let e := (pullback.congrHom C.w.symm (rfl : φ = φ)) ≪≫
    (pullbackRightPullbackFstIso C.fb φ C.j).symm
  let a := e.hom ≫ pullback.snd C.j (pullback.fst C.fb φ)
  have : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (e.hom ≫ pullback.snd C.j (pullback.fst C.fb φ)))
  have : IsFinite C.fb := C.isFinite
  have fφ : IsFinite (pullback.snd C.fb φ) := inferInstance
  have : LocallyOfFiniteType (pullback.snd C.fb φ) := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mp fφ).2
  have : IsLocallyNoetherian Y := IsNoetherian.toIsLocallyNoetherian
  have : IsLocallyNoetherian (pullback C.fb φ : Scheme) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd C.fb φ)
  have : CompactSpace (pullback C.fb φ : Scheme).carrier := QuasiCompact.compactSpace_of_compactSpace (pullback.snd C.fb φ)
  have : IsNoetherian (pullback C.fb φ : Scheme) := ⟨⟩
  have eq : a ≫ pullback.snd C.fb φ = pullback.snd (E.hom ≫ j) φ := by
    simp [a,e,Category.assoc]
  obtain ⟨Z,t,f,q,n,ot,ff,iz,sm,fac⟩ := exists_integralComponent_finiteModel k (u ≫ a)
    (pullback.snd C.fb φ) (pullback.fst C.fb φ ≫ C.q)
  exact ⟨Z,t,f,q,n,ot,ff,iz,sm,fac.trans (by rw [Category.assoc,eq])⟩

/-- Ordinary R¹ of every connected open in the pulled-back cover, with all
finite modules at every invertible prime-power level and arbitrary boundary. -/
theorem curvePullback_firstDirectImage {A : Type} [CommRing A] [IsNoetherianRing A]
    (φ : Spec (.of A) ⟶ Cb) [Smooth φ]
    {S : Scheme.{0}} [ConnectedSpace S] (u : S ⟶ pullback (E.hom ≫ j) φ) [IsOpenImmersion u]
    (ℓ a : ℕ) [Fact ℓ.Prime] (hi : IsUnit (ℓ : k)) (M : ModuleCat.{1} (ZMod (ℓ^(a+1))))
    (fg : Module.Finite (ZMod (ℓ^(a+1))) M) :
    IsConstructibleEtaleModule (ZMod (ℓ^(a+1)))
      (((etaleModuleDirectImage.{0,0} (ZMod (ℓ^(a+1))) (u ≫ pullback.snd (E.hom ≫ j) φ)).rightDerived 1).obj
        ((constantSheaf S.smallEtaleTopology (ModuleCat.{1} (ZMod (ℓ^(a+1))))).obj M)) := by
  obtain ⟨Z,t,f,q,n,ot,ff,iz,sm,fac⟩ := exists_curvePullback_finiteModel k p j E φ u
  have : Nonempty S := ConnectedSpace.toNonempty
  rw [←fac]
  exact smoothProperModel_firstDirectImage_arbitraryBoundary k ℓ hi q f n t a M fg

end DimensionGrowth.Fourier
