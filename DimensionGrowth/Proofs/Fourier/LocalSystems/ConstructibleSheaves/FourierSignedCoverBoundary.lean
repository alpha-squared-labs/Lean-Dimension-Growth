/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSmoothPair
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierAlgebraicSpecializationRanks
import all DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierAlgebraicSpecializationRanks
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishing
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilCompactificationBoundary
import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalCoverOpen
import all DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Estimates.WeilTrivializingCoverLisse

/-! For a signed Fourier phase the first quadratic coefficient is trivial.
The additive torsor therefore suffices to test all the integral precisions.
A smooth proper stratification of that cover permits ramification of the
phase at infinity on the original source. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open PhasePair WeilDeformation BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Descent
variable {k Λ : Type} [Field k] [CommRing Λ] [Finite Λ] [IsNoetherianRing Λ]
  {S X Y : Scheme.{0}} [IsNoetherian S] (s : S ⟶ Spec (.of k))
  (two : (2 : Λ) = 0) (cop : Nat.Coprime 2 (ringChar k))

include two in
omit [Finite Λ] [IsNoetherianRing Λ] in
private theorem killedModTwo {T : Scheme.{0}} (F : EtaleModules.{0,0} Λ T) :
    2 • 𝟙 F = 0 := by
  ext V a
  change (2 : ℕ) • a = 0
  rw [← Nat.cast_smul_eq_nsmul Λ, Nat.cast_ofNat, two, zero_smul]

include s cop two in
/-- A finite coefficient ring of characteristic two is allowed at the
smooth proper leaves, including a non-field quotient of a character order. -/
theorem compactModTwoOfCoverStrata (M : ModuleCat.{1} Λ) (fg : ModuleCat.isFG Λ M)
    {f : X ⟶ S} (strata : SmoothProperStrata S f) (j : CompactificationOf (Over.mk f)) (i : ℤ) :
    IsFiniteTypeLocallyConstant Λ S.smallEtaleTopology
      (relativeCompactCohomology Λ f j ((constantSheaf X.smallEtaleTopology _).obj M) i) := by
  induction strata generalizing i with
  | smoothProper g =>
    exact compactLisseSmoothProperTorsion s g Λ j _ (isFiniteTypeLocallyConstant_constantSheaf _ M fg)
      2 (by decide) cop (killedModTwo two _) i
  | @removeClosed T U Z g _ _ _ a _ _ b _ outside _ _ ambient closed =>
    have : QuasiSeparatedSpace S := @IsLocallyNoetherian.quasiSeparatedSpace S IsNoetherian.toIsLocallyNoetherian
    let jT : CompactificationOf (Over.mk g) := IsCofiltered.nonempty.some
    let V := (DerivedCategory.Plus.singleFunctor _ 0).obj ((constantSheaf U.smallEtaleTopology _).obj M)
    let e := (derivedLowerShriekCompactificationIsoUniv (a ≫ g) (jT.restrictOpen a) j Λ).app
      ⟨V,isTorsionPlus_of_finite Λ U V⟩
    exact isFiniteTypeLocallyConstant_congr _ _ ((DerivedCategory.Plus.homologyFunctor _ i).mapIso e)
      (compactLisseConstantOpen Λ g jT a b outside M i (ambient jT _) (closed _ _)
        (ambient jT _) (closed _ _))

include s two cop in
/-- Compact cohomology descends from a stratified odd-degree finite étale
trivializing cover by the section of the finite étale trace. -/
theorem compactModTwoOfOddCover (M : ModuleCat.{1} Λ) (fg : ModuleCat.isFG Λ M)
    (f : X ⟶ S) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (j : CompactificationOf (Over.mk f)) (e : Y ⟶ X) [IsFinite e] [Etale e]
    (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank e d] (odd : d.Coprime 2)
    (G : EtaleModules.{0,0} Λ X) (triv : (etaleModuleInverseImage.{0,0} Λ e).obj G ≅
      (constantSheaf Y.smallEtaleTopology _).obj M) (strata : SmoothProperStrata S (e ≫ f)) (i : ℤ) :
    IsFiniteTypeLocallyConstant Λ S.smallEtaleTopology (relativeCompactCohomology Λ f j G i) := by
  have : QuasiSeparatedSpace S := @IsLocallyNoetherian.quasiSeparatedSpace S IsNoetherian.toIsLocallyNoetherian
  let I := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ X) 0
  let J := derivedLowerShriek.{0,0} f j Λ
  let H := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ S) i
  let push := etaleModuleDirectImage.{0,0} Λ e
  let L := (constantSheaf Y.smallEtaleTopology _).obj M
  let cover : CompactificationOf (Over.mk (e ≫ f)) := IsCofiltered.nonempty.some
  obtain ⟨t,comp⟩ := exists_etaleModule_unit_comp_eq_id_of_coprime Λ e d G odd (killedModTwo two G)
  let rt : Retract G _ := ⟨(etaleModuleInverseImageAdj.{0,0} Λ e).unit.app G,t,comp⟩
  let W : ObjectProperty (EtaleModules.{0,0} Λ S) := IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} S.smallEtaleTopology Λ
  apply WeilDeformation.weakSerreRetract W (rt.map (I ⋙ J ⋙ H))
  let join := (derivedLowerShriekCompDirectImageIsoOfIsFinite Λ e f j cover).app
    ⟨(DerivedCategory.Plus.singleFunctor _ 0).obj L,isTorsionPlus_of_finite Λ Y _⟩
  let iso := H.mapIso (J.mapIso (I.mapIso (push.mapIso triv) ≪≫
    (Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso push 0).app L) ≪≫ join.symm)
  exact W.prop_of_iso iso.symm (compactModTwoOfCoverStrata s two cop M fg strata cover i)
end Descent

section Signed
open Stacks.ArtinSchreier ArtinSchreierTwist.SchemeMonodromy ArtinSchreierTwist.FiniteCoefficients
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
  [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))]
  (r w : A) (unit : IsUnit w) (et : Algebra.Etale A (KummerSign.Cover w))
  (odd : ringChar k ≠ 2) (B : BigEtaleSite.{0}) (Y : B.Scheme) [IsNoetherian Y.obj]
  (s : Y.obj ⟶ Spec (.of k)) (f : Spec (.of A) ⟶ Y.obj)
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] (j : CompactificationOf (Over.mk f))
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "D" => Stacks.ArtinSchreier.Ring k r
local notation "π" => coverHom k A r
local notation "O" => ↥(characterOrder ι ψ)
local notation "R" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "q₁" => (orderLevelMap ι ψ 1).comp (modPow k 1)
local notation "G" => finiteEtaleSignedCoefficient (q₁) w et r (originalOrderCharacter ι ψ 0)

include s odd unit in
/-- A connected Artin–Schreier cover with smooth proper strata controls the
original signed compact image in all degrees and precisions after every
parameter pullback. The quadratic unit and the additive character are arbitrary. -/
theorem signedOrder_of_additiveCoverStrata [ConnectedSpace (Spec (.of (D)))]
    (strata : SmoothProperStrata Y.obj ((π) ≫ f)) {T : Scheme.{0}} (g : T ⟶ Y.obj) :
    ∀ n : ℕ, ∀ i : ℤ, IsFiniteTypeLocallyConstant (R n) T.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (R n) g).obj (signedOrderCompactCohomology w et r B Y f j ι ψ n i)) := by
  have two : IsUnit (2:A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k A)
  have zero : (2 : R 0) = 0 := by
    change Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^1) (2:O) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,pow_one]
    exact Ideal.subset_span (Set.mem_singleton _)
  let P := Spec (.of A)
  let K := P.residueField (genericPoint P)
  let x := (algebraicClosureGeometricPoint K (AlgebraicClosure K)).map (P.fromSpecResidueField (genericPoint P))
  let site := BigEtaleSite.containing P
  let mem := BigEtaleSite.contains_containing P
  let M := ModuleCat.of (R 0) (ULift.{1} (R 0))
  let φ : A →ₐ[k] D := IsScalarTower.toAlgHom k A (D)
  obtain ⟨ea⟩ := signedCoefficient_modTwo_additiveIso (q₁) w unit two et zero r (originalOrderCharacter ι ψ 0) site mem x
  have size := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (π) mem
  obtain ⟨ec⟩ := nonempty_etaleModuleInverseImage_artinSchreierLevelSheaf_iso_constantSheaf_of_basePoint
    (k:=k) («A»:=A) (Λ:=(R 0)) (ψ:=originalOrderCharacter ι ψ 0) (B:=site) (hX:=mem)
    (φ:=φ) (hX':=size) («e»:=𝟙 _) (c:=AdjoinRoot.root (poly k r))
    (by change algebraMap A (D) r = _; rw [root_pow_card]; ring) (Category.id_comp _).symm (fibreLift (k:=k) r x)
  have fg : Module.Finite (R 0) M :=
    Module.Finite.equiv (ULift.moduleEquiv : ULift.{1} (R 0) ≃ₗ[R 0] (R 0)).symm
  have : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (π) (Fintype.card k) := artinSchreierCoverRank k A r
  have cop := (Nat.coprime_primes Nat.prime_two (CharP.char_is_prime k (ringChar k))).mpr odd.symm
  have card := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two odd))
  apply signedOrder_allPrecisions_afterInverseImage ι ψ w et r B Y f j unit odd g
  intro i
  exact isFiniteTypeLocallyConstant_etaleModuleInverseImage_of_hom g _ _
    (compactModTwoOfOddCover s zero cop M fg f j (π) (Fintype.card k) card (G)
      ((etaleModuleInverseImage.{0,0} (R 0) (π)).mapIso ea ≪≫ ec) strata i)

include s odd unit in
/-- The same geometric boundary test compares the characteristic-zero ranks
of the original inverse systems at any two points of a connected parameter scheme. -/
theorem additiveCoverStrata_geometricRanks [ConnectedSpace (Spec (.of (D)))]
    (strata : SmoothProperStrata Y.obj ((π) ≫ f)) (Z : B.Scheme) [ConnectedSpace Z.obj]
    (g : Z.obj ⟶ Y.obj) (x y : GeometricPoint Z.obj) (i : ℤ) :
    geometricSignedFibreRank ι w et r B Y f j ψ (x.map g) i =
      geometricSignedFibreRank ι w et r B Y f j ψ (y.map g) i := by
  have loc := signedOrder_of_additiveCoverStrata r w unit et odd B Y s f j ι ψ strata g
  exact signedStratum_fibreOrderRank_eq ι ψ w et r B Y f j Z g i (fun n ↦ loc n i) x y

private instance properCoverNoetherian (M : CompactificationOf (Over.mk ((π) ≫ f))) : IsNoetherian M.space where
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace M.toBase
  toIsLocallyNoetherian := @LocallyOfFiniteType.isLocallyNoetherian _ _ M.toBase
    M.property.2.toLocallyOfFiniteType IsNoetherian.toIsLocallyNoetherian

include s odd unit in
/-- It is enough to verify relative smoothness of the compactified additive
cover and the multiple intersections of the reduced components at infinity. -/
theorem signedOrder_of_additiveCoverBoundary [ConnectedSpace (Spec (.of (D)))]
    (M : CompactificationOf (Over.mk ((π) ≫ f)))
    (smooth : smoothIntersections (reducedBoundaryComponent M.immersion.opensRange) M.toBase
      (boundaryComponentList M.immersion.opensRange) (𝟙 M.space)) {T : Scheme.{0}} (g : T ⟶ Y.obj) :
    ∀ n : ℕ, ∀ i : ℤ, IsFiniteTypeLocallyConstant (R n) T.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (R n) g).obj (signedOrderCompactCohomology w et r B Y f j ι ψ n i)) :=
  signedOrder_of_additiveCoverStrata r w unit et odd B Y s f j ι ψ (strataOfReducedBoundary M smooth) g

end Signed
end DimensionGrowth.Fourier
