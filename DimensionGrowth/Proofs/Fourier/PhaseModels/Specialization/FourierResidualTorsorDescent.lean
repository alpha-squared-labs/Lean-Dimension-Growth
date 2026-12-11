/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalRootExcision
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalCoverOpen
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LocallyConstantUnibranch

/-! The character twist on an open phase curve disappears on its full
Artin–Schreier torsor. Trace transfers local constancy of the resulting
untwisted compact cohomology to the original parameter scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.ArtinSchreier Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Trace
variable {Λ : Type} [CommRing Λ] [Finite Λ] [IsNoetherianRing Λ]
    {S U V : Scheme.{0}} [CompactSpace S] [QuasiSeparatedSpace S]
    (f : U ⟶ S) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (j : CompactificationOf (Over.mk f)) (v : V ⟶ U) [IsFinite v] [Etale v]
    (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank v d] (invert : IsUnit (d : Λ))
    (J : CompactificationOf (Over.mk (v ≫ f))) (G : EtaleModules.{0,0} Λ U)
include invert in
/-- For an arbitrary finite coefficient ring and any sheaf, the
degree-invertible finite étale trace works directly on each compact
cohomology sheaf on the parameter scheme. -/
theorem residualCompactLisse_of_cover (i : ℤ)
    (on : IsFiniteTypeLocallyConstant Λ S.smallEtaleTopology (PhasePair.relativeCompactCohomology Λ (v ≫ f) J
      ((etaleModuleInverseImage.{0,0} Λ v).obj G) i)) :
    IsFiniteTypeLocallyConstant Λ S.smallEtaleTopology (PhasePair.relativeCompactCohomology Λ f j G i) := by
  have : IsIso (d • 𝟙 G) := by
    rw [←Nat.cast_smul_eq_nsmul Λ,←invert.unit_spec]
    refine ⟨⟨(↑invert.unit⁻¹ : Λ) • 𝟙 G,?_,?_⟩⟩ <;>
      simp only [Linear.smul_comp,Linear.comp_smul,Category.id_comp,smul_smul,Units.mul_inv,Units.inv_mul,one_smul]
  obtain ⟨r,hr⟩ := exists_etaleModule_unit_comp_eq_id_of_isIso_nsmul Λ v d G
  let u := (etaleModuleInverseImageAdj.{0,0} Λ v).unit.app G
  let G' := (etaleModuleInverseImage.{0,0} Λ v).obj G
  let Φ := DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLowerShriek.{0,0} f j Λ ⋙ DerivedCategory.Plus.homologyFunctor _ i
  let P : ObjectProperty (EtaleModules.{0,0} Λ S) := IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} S.smallEtaleTopology Λ
  apply prop_of_retract_of_isWeakSerreClass P (Φ.map u) (Φ.map r) (by rw [←Φ.map_comp,hr]; exact Φ.map_id G)
  let sing := (DerivedCategory.Plus.singleFunctor _ 0).obj G'
  let cmp := (derivedLowerShriekCompDirectImageIsoOfIsFinite Λ v f j J).app
    ⟨sing,isTorsionPlus_of_finite Λ _ sing⟩
  obtain ⟨single⟩ := nonempty_derivedDirectImage_singleFunctor_iso_of_isIntegralHom v Λ G'
  exact P.prop_of_iso ((DerivedCategory.Plus.homologyFunctor _ i).mapIso
    (cmp ≪≫ (derivedLowerShriek.{0,0} f j Λ).mapIso single)) on
end Trace

section Phase
variable (k : Type) [Field k] [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ] (χ : AddChar k Λ)
  (B : BigEtaleSite.{0}) (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
  {A : Type} [CommRing A] [Algebra k A]
local notation "phase" r:arg => affineFourierPhase k Λ χ B o r
local notation "sp" φ:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom φ))
local notation "I" a:arg => etaleModuleInverseImage.{0,0} Λ a
local notation "unitSh" Y:arg => etaleModuleConstantSheaf Λ (ModuleCat.of Λ (ULift.{1} Λ)) Y
/-- Every actual additive coboundary on every affine parameter algebra
has trivial character sheaf. A fixed universal connected line furnishes
the comparison, including over nonnormal or disconnected test rings. -/
def affinePhase_coboundaryTrivial (z : A) : phase (z^Fintype.card k-z) ≅ unitSh (Spec (.of A)) := by
  let x := (Polynomial.X : Polynomial k)
  let φ := Polynomial.aeval (R:=k) (x^(Fintype.card k)-x)
  let τ := Polynomial.aeval (R:=k) z
  have connected : ConnectedSpace (Spec (.of (Polynomial k))) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum (Polynomial k)))
  apply Nonempty.some
  apply nonempty_etaleModuleInverseImage_artinSchreierLevelSheaf_iso_constantSheaf_of_basePoint
    (k:=k) («A»:=Polynomial k) (Λ:=Λ) (ψ:=χ) (B:=B) (hX:=schemeSizeBelow_spec_polynomial k B)
    (φ:=φ) (hX':=schemeSizeBelow_spec_polynomial k B) (e:=sp τ) (c:=x) (by simp [φ,x]) _ o
  rw [←Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change (Polynomial.aeval (R:=k) (z^Fintype.card k-z)).toRingHom = (τ.comp φ).toRingHom
  exact congrArg AlgHom.toRingHom (Polynomial.algHom_ext (by simp [τ,φ,x]))

variable [Nontrivial A] (r : A)
local notation "E" => Stacks.ArtinSchreier.Ring k r
local notation "v" => coverHom k A r
/-- The genuine normalized Fourier line pulls back to the unit on the
full finite étale cover in the moving parameter. -/
def affinePhase_onAdditiveCover : (I (v)).obj (phase r) ≅ unitSh (Spec (.of (E))) := by
  let φ := IsScalarTower.toAlgHom k A (E)
  let z := AdjoinRoot.root (poly k r)
  have eq : φ r = z^(Fintype.card k)-z := by
    change algebraMap A (E) r = z^(Fintype.card k)-z
    rw [show z^(Fintype.card k) = _ from root_pow_card k r]
    ring
  exact affineFourierPhase_pullback k Λ χ B o φ r ≪≫
    eqToIso (congrArg (fun a ↦ phase a) eq) ≪≫ affinePhase_coboundaryTrivial k Λ χ B o z
variable {U V S : Scheme.{0}} [CompactSpace S] [QuasiSeparatedSpace S]
  (h : U ⟶ Spec (.of A)) (f : U ⟶ S) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  (j : CompactificationOf (Over.mk f)) (e : V ⟶ U) (a : V ⟶ Spec (.of (Stacks.ArtinSchreier.Ring k r)))
  (sq : IsPullback a e (Stacks.ArtinSchreier.coverHom k A r) h)
  (J : CompactificationOf (Over.mk (e ≫ f))) (F : EtaleModules.{0,0} Λ U)

include sq in
/-- On an arbitrary pullback of the marked phase line, every twisted
compact cohomology sheaf is lisse whenever its untwisted counterpart
on the full additive torsor is lisse. The degree of the torsor is a
unit over any binary coefficient algebra in odd residue characteristic. -/
theorem residualTwistLisse_of_additiveCover [IsNoetherianRing Λ] (ρ : ZMod 2 →+* Λ) (odd : ringChar k ≠ 2)
    (i : ℤ) (on : IsFiniteTypeLocallyConstant Λ S.smallEtaleTopology
      (PhasePair.relativeCompactCohomology Λ (e ≫ f) J ((I e).obj F) i)) :
    IsFiniteTypeLocallyConstant Λ S.smallEtaleTopology (PhasePair.relativeCompactCohomology Λ f j
      (F ⊗ (I h).obj (phase r)) i) := by
  have fr := WeilDeformation.artinSchreierCoverRank k A r
  have : Stacks.Morphisms.IsFiniteLocallyFreeOfRank e (Fintype.card k) :=
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback sq
  have : IsFinite (v) := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr
    (Module.Finite.of_basis (ArtinSchreierTwist.finiteEtale_fibre k A r).2.some))
  have : Etale (v) := (HasRingHomProperty.Spec_iff (P:=@Etale)).mpr
    (RingHom.etale_algebraMap.mpr (ArtinSchreierTwist.finiteEtale_fibre k A r).1)
  have : IsFinite e := MorphismProperty.of_isPullback (P:=@IsFinite) sq inferInstance
  have : Etale e := MorphismProperty.of_isPullback (P:=@Etale) sq inferInstance
  have parity : (Fintype.card k : ZMod 2) = 1 :=
    (ZMod.natCast_mod (Fintype.card k) 2).symm.trans (by rw [FiniteField.odd_card_of_char_ne_two odd]; rfl)
  have invert : IsUnit (Fintype.card k : Λ) := by
    rw [show (Fintype.card k : Λ) = 1 by simpa only [map_one,map_natCast] using congrArg ρ parity]
    exact isUnit_one
  let N := affineFourierPhase k Λ χ B o r
  let b : (I e).obj ((I h).obj N) ≅ 𝟙_ (EtaleModules.{0,0} Λ V) :=
    (etaleModuleInverseImageCompObjIso Λ e h N).symm ≪≫
      eqToIso (congrArg (fun w ↦ (I w).obj N) sq.w.symm) ≪≫ etaleModuleInverseImageCompObjIso Λ a (v) N ≪≫
      (I a).mapIso (affinePhase_onAdditiveCover k Λ χ B o r) ≪≫
      (etaleModuleInverseImageConstantIso Λ a).app _ ≪≫
      (Sheaf.tensorUnitIsoConstantSheaf V.smallEtaleTopology (ModuleCat.{1} Λ)).symm
  let H := DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLowerShriek.{0,0} (e ≫ f) J Λ ⋙
    DerivedCategory.Plus.homologyFunctor _ i
  let iso := (Functor.Monoidal.μIso (I e) F ((I h).obj N)).symm ≪≫ (Iso.refl _ ⊗ᵢ b) ≪≫ (ρ_ ((I e).obj F))
  exact residualCompactLisse_of_cover f j e _ invert J _ i
    (isFiniteTypeLocallyConstant_congr _ _ (H.mapIso iso.symm) on)
end Phase

end DimensionGrowth.Fourier
