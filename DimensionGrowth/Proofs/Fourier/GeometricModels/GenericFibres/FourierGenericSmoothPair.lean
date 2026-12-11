/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedAdicGenericOpen
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.SmoothModels.WeilSmoothProperBoundary
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedAllPrecisionOpen
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOrderCharacterSheaf
import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteEtaleAdicShriek
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LowerShriekLocallyConstantClosure
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFlatLevelZeroDegreeZero
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.IotaRealizableSheaf
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierKernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleExtRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule

/-! Local constancy on the whole base of a smooth proper family with
smooth proper closed boundary. The relative fibre can vary in moduli.
We use local constancy of smooth proper direct images (Stacks Project,
Tag 0GLI, using specialization Tag 0GKD) and the relative open-closed triangle. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Opposite
open Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open PhasePair WeilDeformation
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  etaleModuleRestriction_preservesFiniteLimits etaleModuleRestriction_preservesFiniteColimits
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
  signedAdicGenericAdjoint signedAdicGenericOverSheafify signedAdicGenericSheafify
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

section FiniteLevel
variable {X S U Z : Scheme.{0}} {k : Type} [Field k] (s : S ⟶ Spec (.of k)) [IsNoetherian S]
    (f : X ⟶ S) [Smooth f] [IsProper f] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ]

include s

/-- Smooth proper base change permits coefficients over an infinite ring
as long as a fixed integer invertible on the fibres kills the sheaf. -/
theorem compactLisseSmoothProperTorsion (j : CompactificationOf (Over.mk f)) (F : EtaleModules.{0,0} Λ X)
    (loc : IsFiniteTypeLocallyConstant Λ X.smallEtaleTopology F)
    (m : ℕ) (pos : 0 < m) (cop : m.Coprime (ringChar k)) (kill : m • 𝟙 F = 0) (i : ℤ) :
    IsFiniteTypeLocallyConstant Λ S.smallEtaleTopology (relativeCompactCohomology Λ f j F i) := by
  let : QuasiSeparatedSpace S := @IsLocallyNoetherian.quasiSeparatedSpace S IsNoetherian.toIsLocallyNoetherian
  let D := etaleModuleDirectImage.{0,0} Λ f
  let A := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ X) 0
  let K := A.obj F
  have hK : m • 𝟙 K = 0 := by rw [←A.map_id,←A.map_nsmul,kill,A.map_zero]
  let e := (derivedLowerShriekCompactificationIsoUniv f j (CompactificationOf.ofProper f) Λ).app
    ⟨K,isTorsionPlus_of_nsmul_id_eq_zero K m pos hK⟩
  let cmp : relativeCompactCohomology Λ f j F i ≅ (D.rightDerivedPlus i).obj F :=
    (DerivedCategory.Plus.homologyFunctor _ i).mapIso (e ≪≫ (derivedLowerShriekOfProperIso Λ f).app K)
  let W : ObjectProperty (EtaleModules.{0,0} Λ S) := IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} S.smallEtaleTopology Λ
  apply W.prop_of_iso cmp.symm
  by_cases neg : i < 0
  · exact W.prop_of_isZero (Functor.isZero_rightDerivedPlus_of_neg D F i neg)
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat,by omega⟩
  apply W.prop_of_iso ((Stacks.DerivedIndexing.rightDerivedIso D n).app F)
  apply isFiniteTypeLocallyConstantModuleSheaf_rightDerived_of_smooth_of_isProper_of_isNoetherian f Λ F loc _ n
  intro x
  let a : k →+* x.residueField := (Spec.preimage (x.hom ≫ f ≫ s)).hom
  let : Algebra k x.residueField := a.toAlgebra
  refine ⟨m,pos,Or.inr (Algebra.ringChar_eq k x.residueField ▸ cop),?_⟩
  exact Purity.nsmul_eq_zero_stalk_of_nsmul_id
    (show m • 𝟙 ((etaleModuleForget Λ X).obj F) = 0 by rw [←(etaleModuleForget Λ X).map_id,←(etaleModuleForget Λ X).map_nsmul,kill,Functor.map_zero]) x

/-- Removing a smooth proper closed part preserves local constancy of
compact images for a lisse bounded-torsion sheaf extending over the
ambient family. The conclusion holds for any chosen compactification. -/
theorem compactLisseSmoothPairTorsion (u : U ⟶ X) [IsOpenImmersion u] [QuasiCompact u]
    (z : Z ⟶ X) [IsClosedImmersion z] [Smooth (z ≫ f)]
    (outside : Set.range u.base = (Set.range z.base)ᶜ)
    (j : CompactificationOf (Over.mk (u ≫ f))) (F : EtaleModules.{0,0} Λ X)
    (loc : IsFiniteTypeLocallyConstant Λ X.smallEtaleTopology F)
    (m : ℕ) (pos : 0 < m) (cop : m.Coprime (ringChar k)) (kill : m • 𝟙 F = 0) (i : ℤ) :
    IsFiniteTypeLocallyConstant Λ S.smallEtaleTopology
      (relativeCompactCohomology Λ (u ≫ f) j ((etaleModuleInverseImage.{0,0} Λ u).obj F) i) := by
  let : QuasiSeparatedSpace S := @IsLocallyNoetherian.quasiSeparatedSpace S IsNoetherian.toIsLocallyNoetherian
  let jX := CompactificationOf.ofProper f
  let A T := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ T) 0
  let H n := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ S) n
  let W : ObjectProperty (EtaleModules.{0,0} Λ S) := IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} S.smallEtaleTopology Λ
  let V := etaleModuleInverseImage.{0,0} Λ z
  let G := etaleModuleInverseImage.{0,0} Λ u
  have Gkill : m • 𝟙 ((A U).obj (G.obj F)) = 0 := by
    change m • 𝟙 ((G ⋙ A U).obj F) = 0
    rw [←(G ⋙ A U).map_id,←(G ⋙ A U).map_nsmul,kill,Functor.map_zero]
  let jc := (derivedLowerShriekCompactificationIsoUniv (u ≫ f) (jX.restrictOpen u) j Λ).app
    ⟨_,isTorsionPlus_of_nsmul_id_eq_zero _ m pos Gkill⟩
  let openIso := (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (etaleModuleRestriction.{0,0} Λ u) 0).app F ≪≫
    (A U).mapIso (((etaleModuleInverseImageRestrictionIso.{0,0} Λ u).app F).symm)
  let closedIso := (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle V 0).app F
  have el (a : ℤ) := compactLisseSmoothProperTorsion s f Λ jX F loc m pos cop kill a
  have cl (a : ℤ) := compactLisseSmoothProperTorsion s (z ≫ f) Λ (jX.restrictClosed z) (V.obj F)
    (isFiniteTypeLocallyConstant_etaleModuleInverseImage_of_hom z Λ F loc) m pos cop
    (by rw [←V.map_id,←V.map_nsmul,kill,V.map_zero]) a
  let ec (a : ℤ) := (H a).mapIso ((derivedLowerShriek.{0,0} (z ≫ f) (jX.restrictClosed z) Λ).mapIso closedIso)
  let eo := (H i).mapIso ((derivedLowerShriek.{0,0} (u ≫ f) (jX.restrictOpen u) Λ).mapIso openIso ≪≫ jc)
  exact W.prop_of_iso eo (compactLisseOpenOfClosed Λ f jX u z outside ((A X).obj F) i
    (el _) (W.prop_of_iso (ec _).symm (cl _)) (el _) (W.prop_of_iso (ec _).symm (cl _)))
end FiniteLevel

section Adic
variable (B : BigEtaleSite.{0}) {X U S : B.Scheme} [IsNoetherian U.obj] [IsNoetherian X.obj] [IsNoetherian S.obj]
  {k : Type} [Field k] (s : S.obj ⟶ Spec (.of k)) (cop : Nat.Coprime 2 (ringChar k))
  (f : X ⟶ S) [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  (u : U ⟶ X) [IsOpenImmersion (B.inclusion.map u)] [QuasiCompact (B.inclusion.map u)]
  {Z : Scheme.{0}} (z : Z ⟶ X.obj) [IsClosedImmersion z] [Smooth (z ≫ B.inclusion.map f)]
  (outside : Set.range (B.inclusion.map u).base = (Set.range z.base)ᶜ)
  (j : CompactificationOf (Over.mk (B.inclusion.map (u ≫ f))))

include s cop outside in
/-- On every smooth proper pair, the ordinary adic compact images of the
restriction of a lisse lattice are lisse on the whole parameter base in
every degree. This includes non-isotrivial marked curves with smooth
boundary as well as higher-dimensional pairs. -/
theorem smoothPair_adicShriek_isLisse (G : LAdicSheaf.{0,1} B X 2) (loc : G.IsLisse) (i : ℕ) :
    (LAdicSheaf.higherDirectImageShriek B 2 (u ≫ f) j (SmallEtale.LAdicSheaf.inverseImage u G) i).IsLisse := by
  let F := LAdicSheaf.flatModel B 2 G
  let Q := (LAdicSheaf.padicTower B X 2 F).obj (op 0)
  have hQ := LAdicSheaf.isFiniteTypeLocallyConstant_padicTower_of_isLisse B X 2 F
    (LAdicSheaf.isLisse_flatModel B 2 G loc) 0
  have kill : 2 • 𝟙 Q = 0 := LAdicSheaf.pow_nsmul_id_padicTower_obj B 2 F 0
  apply LAdicSheaf.isLisse_higherDirectImageShriek_of_levelZero B 2 (u ≫ f) j _ _ i
  intro d
  let L := lowerShriekHomology ℤ_[2] (B.inclusion.map (u ≫ f)) j d
  let cmp := L.mapIso (LAdicSheaf.flatModelLevelZeroInverseImageIso B 2 u G) ≪≫
    lowerShriekHomologyIsoHomologyDerivedLowerShriek ℤ_[2] (B.inclusion.map (u ≫ f)) j _ d
  exact isFiniteTypeLocallyConstant_congr _ _ cmp.symm
    (compactLisseSmoothPairTorsion s (B.inclusion.map f) ℤ_[2] (B.inclusion.map u) z outside j Q hQ 2
      (by decide) cop kill d)

end Adic

section ModTwoSign
open BettiPhaseGraph Stacks.ArtinSchreier ArtinSchreierTwist.SchemeMonodromy
variable {k A R Λ : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    [ConnectedSpace (Spec (.of A))] [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))]
    [CommRing R] [CommRing Λ] [Finite Λ]

/-- On a normal integral affine source the integral quadratic sign disappears
after reduction to characteristic two, leaving the original additive sheaf. -/
theorem signedCoefficient_modTwo_additiveIso (q : R →+* Λ) (w : A) (unit : IsUnit w) (two : IsUnit (2:A))
    (et : Algebra.Etale A (KummerSign.Cover w)) (zero : (2:Λ) = 0) (r : A) (χ : AddChar k Λ) :
    ∀ (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A))) (x : GeometricPoint (Spec (.of A))),
      Nonempty (finiteEtaleSignedCoefficient q w et r χ ≅
        artinSchreierLevelSheaf k A r Λ χ B hA x (fibreLift (k:=k) r x)) := by
  intro B hA x
  have trivial (a : ℤˣ) : Units.map (Int.castRingHom Λ).toMonoidHom a = 1 := by
    rcases Int.units_eq_one_or a with rfl | rfl
    · exact map_one _
    · apply Units.ext
      change ((-1 : ℤ) : Λ) = 1
      rwa [Int.cast_neg,Int.cast_one,neg_eq_iff_add_eq_zero,one_add_one_eq_two]
  have same : signedFiniteCharacter w unit two r χ x = artinSchreierCharacter k A r χ x (fibreLift (k:=k) r x) := by
    apply MonoidHom.ext
    intro a
    simp only [signedFiniteCharacter,MonoidHom.mul_apply,MonoidHom.comp_apply,trivial,mul_one]
  obtain ⟨ew⟩ := signedTensorSheafIso q w unit two et r χ x B hA
  refine ⟨ew ≪≫ eqToIso ?_⟩
  unfold artinSchreierLevelSheaf
  congr 2

/-- At first dyadic precision the original signed layer agrees with the
one for the constant unit and the same additive phase. -/
theorem signedCoefficient_modTwo_unitIso (q : R →+* Λ) (w : A) (unit : IsUnit w) (two : IsUnit (2:A))
    (et : Algebra.Etale A (KummerSign.Cover w)) (zero : (2:Λ) = 0) (r : A) (χ : AddChar k Λ) :
    Nonempty (finiteEtaleSignedCoefficient q w et r χ ≅
      finiteEtaleSignedCoefficient q (1:A) (KummerSign.cover_finiteEtale 1 isUnit_one two).1 r χ) := by
  let P := Spec (.of A)
  let K := P.residueField (genericPoint P)
  let x := (algebraicClosureGeometricPoint K (AlgebraicClosure K)).map (P.fromSpecResidueField (genericPoint P))
  let B := BigEtaleSite.containing P
  let hA := BigEtaleSite.contains_containing P
  obtain ⟨ew⟩ := signedCoefficient_modTwo_additiveIso q w unit two et zero r χ B hA x
  obtain ⟨eo⟩ := signedCoefficient_modTwo_additiveIso q (1:A) isUnit_one two
    (KummerSign.cover_finiteEtale 1 isUnit_one two).1 zero r χ B hA x
  exact ⟨ew ≪≫ eo.symm⟩
end ModTwoSign

section OrderLevels
open BettiPhaseGraph EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r w : A) (unit : IsUnit w) (et : Algebra.Etale A (KummerSign.Cover w))
  (odd : ringChar k ≠ 2) (B : BigEtaleSite.{0}) (Y : B.Scheme) [IsNoetherian Y.obj]
  (s : Y.obj ⟶ Spec (.of k)) {X Z : Scheme.{0}} (f : X ⟶ Y.obj) [Smooth f] [IsProper f]
  (u : Spec (.of A) ⟶ X) [IsOpenImmersion u] [QuasiCompact u]
  (z : Z ⟶ X) [IsClosedImmersion z] [Smooth (z ≫ f)]
  (outside : Set.range u.base = (Set.range z.base)ᶜ) (j : CompactificationOf (Over.mk (u ≫ f)))
local notation "O" => ↥(characterOrder ι ψ)
local notation "R" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "q₁" => (orderLevelMap ι ψ 1).comp (modPow k 1)
local notation "F₁" => finiteEtaleSignedCoefficient (q₁) w et r (originalOrderCharacter ι ψ 0)
private theorem characterOrder_first_two : (2 : R 0) = 0 := by
  change Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^1) (2:O) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem,pow_one]
  exact Ideal.subset_span (Set.mem_singleton _)
include outside odd unit s in
/-- To control the actual Artin–Schreier–Kummer sheaves at all positive
precisions, only their first coefficient has to extend across the smooth
proper boundary. On every base change the resulting relative cohomology
sheaves are still lisse. -/
theorem signedOrder_smoothPair_allPrecisions
    (F : EtaleModules.{0,0} (R 0) X) (loc : IsFiniteTypeLocallyConstant (R 0) X.smallEtaleTopology F)
    (extend : (etaleModuleInverseImage.{0,0} (R 0) u).obj F ≅ (F₁))
    {T : Scheme.{0}} (g : T ⟶ Y.obj) :
    ∀ n : ℕ, ∀ i : ℤ, IsFiniteTypeLocallyConstant (R n) T.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (R n) g).obj (signedOrderCompactCohomology w et r B Y (u ≫ f) j ι ψ n i)) := by
  have h₂ := characterOrder_first_two ι ψ
  have kill : 2 • 𝟙 F = 0 := by
    ext V a
    change (2 : ℕ) • a = 0
    rw [←Nat.cast_smul_eq_nsmul (R 0),Nat.cast_ofNat,h₂]
    exact zero_smul (R 0) a
  have cop := (Nat.coprime_primes Nat.prime_two (CharP.char_is_prime k (ringChar k))).mpr odd.symm
  apply signedOrder_allPrecisions_afterInverseImage ι ψ w et r B Y (u ≫ f) j unit odd g
  intro i
  let J := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} (R 0) (Spec (.of A))) 0
  let V := derivedLowerShriek.{0,0} (u ≫ f) j (R 0)
  let H := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (R 0) Y.obj) i
  exact isFiniteTypeLocallyConstant_etaleModuleInverseImage_of_hom g _ _
    (isFiniteTypeLocallyConstant_congr _ _ ((J ⋙ V ⋙ H).mapIso extend)
      (compactLisseSmoothPairTorsion s f (R 0) u z outside j F loc 2 (by decide) cop kill i))

include outside odd unit s in
/-- On a normal integral affine chart only the first layer with constant
quadratic unit must extend. The quadratic unit of the original tower
may vary freely on the fibres and need not extend over the boundary. -/
theorem signedOrder_smoothPair_of_unweightedFirst
    [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] (two : IsUnit (2:A))
    (F : EtaleModules.{0,0} (R 0) X) (loc : IsFiniteTypeLocallyConstant (R 0) X.smallEtaleTopology F)
    (extend : (etaleModuleInverseImage.{0,0} (R 0) u).obj F ≅ finiteEtaleSignedCoefficient (q₁)
      (1:A) (KummerSign.cover_finiteEtale 1 isUnit_one two).1 r (originalOrderCharacter ι ψ 0))
    {T : Scheme.{0}} (g : T ⟶ Y.obj) : ∀ n : ℕ, ∀ i : ℤ, IsFiniteTypeLocallyConstant (R n) T.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (R n) g).obj (signedOrderCompactCohomology w et r B Y (u ≫ f) j ι ψ n i)) := by
  obtain ⟨same⟩ := signedCoefficient_modTwo_unitIso (q₁) w unit two et (characterOrder_first_two ι ψ)
    r (originalOrderCharacter ι ψ 0)
  exact signedOrder_smoothPair_allPrecisions ι ψ r w unit et odd B Y s f u z outside j F loc (extend ≪≫ same.symm) g

include outside odd unit s in
/-- An additive coboundary and an arbitrary quadratic unit have locally
constant compact cohomology in every degree at every finite precision on
the entire base of a smooth proper pair. -/
theorem signedOrder_smoothPair_of_coboundary
    [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] (c : A) (root : c^Fintype.card k - c = r)
    {T : Scheme.{0}} (g : T ⟶ Y.obj) : ∀ n : ℕ, ∀ i : ℤ, IsFiniteTypeLocallyConstant (R n) T.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (R n) g).obj (signedOrderCompactCohomology w et r B Y (u ≫ f) j ι ψ n i)) := by
  let P := Spec (.of A)
  let K := P.residueField (genericPoint P)
  let x := (algebraicClosureGeometricPoint K (AlgebraicClosure K)).map (P.fromSpecResidueField (genericPoint P))
  let D := BigEtaleSite.containing P
  let hA := BigEtaleSite.contains_containing P
  have two : IsUnit (2:A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k A)
  obtain ⟨ea⟩ := signedCoefficient_modTwo_additiveIso (q₁) w unit two et (characterOrder_first_two ι ψ)
    r (originalOrderCharacter ι ψ 0) D hA x
  obtain ⟨ec⟩ := Stacks.ArtinSchreier.nonempty_artinSchreierLevelSheaf_iso_constantSheaf_of_sub_eq
    k A r (R 0) (originalOrderCharacter ι ψ 0) D hA c root x (ArtinSchreierTwist.SchemeMonodromy.fibreLift (k:=k) r x)
  let M := ModuleCat.of (R 0) (ULift.{1} (R 0))
  have fin : Module.Finite (R 0) M :=
    Module.Finite.equiv (ULift.moduleEquiv : ULift.{1} (R 0) ≃ₗ[R 0] (R 0)).symm
  exact signedOrder_smoothPair_allPrecisions ι ψ r w unit et odd B Y s f u z outside j
    ((constantSheaf X.smallEtaleTopology _).obj M) (isFiniteTypeLocallyConstant_constantSheaf _ M fin)
    ((etaleModuleInverseImageConstantIso (R 0) u).app M ≪≫ ec.symm ≪≫ ea.symm) g

end OrderLevels

section Signed
open BettiPhaseGraph EllipticArtinSchreier
variable (B : BigEtaleSite.{0}) {k L A : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L]
    [CommRing A] [Nontrivial A] [Algebra L A] [ConnectedSpace (Spec (.of A))] [IsNoetherianRing A]
    (hA : B.Contains (Spec (.of A))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r w : A)
    (unit : IsUnit w) (two : IsUnit (2:A)) (x : GeometricPoint (Spec (.of A)))
local notation "Y" => B.obj _ hA
local notation "G" => signedOrderAdicSheaf (L:=L) ι ψ r w unit two x B hA
local instance smoothPairSignedBaseNoetherian : IsNoetherian (B.obj _ hA).obj :=
  inferInstanceAs (IsNoetherian (Spec (.of A)))
local notation "inv₂" a:arg => @SmallEtale.LAdicSheaf.inverseImage B _ _ a 2 Nat.fact_prime_two
  (signedAdicGenericAdjoint B) (signedAdicGenericOverSheafify B) (signedAdicGenericSheafify B) _ _
local notation "im₂" a:arg => @LAdicSheaf.higherDirectImageShriek B 2 Nat.fact_prime_two
  (signedAdicGenericAdjoint B) (signedAdicGenericOverSheafify B) (signedAdicGenericSheafify B) _ _ _ _ a

/-- A parameter-dependent additive phase and Kummer unit restrict to the
full signed coefficient on the marked family. Its compact direct images
are lisse without shrinking the base, even for a non-isotrivial family. -/
theorem signedOrderAdic_smoothPair_fromBase {X U : B.Scheme} [IsNoetherian X.obj] [IsNoetherian U.obj]
    (cop : Nat.Coprime 2 (ringChar L)) (f : X ⟶ (Y)) [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
    (u : U ⟶ X) [IsOpenImmersion (B.inclusion.map u)] [QuasiCompact (B.inclusion.map u)]
    {Z : Scheme.{0}} (z : Z ⟶ X.obj) [IsClosedImmersion z] [Smooth (z ≫ B.inclusion.map f)]
    (outside : Set.range (B.inclusion.map u).base = (Set.range z.base)ᶜ)
    (j : CompactificationOf (Over.mk (B.inclusion.map (u ≫ f)))) (i : ℕ) :
    ((im₂ (u ≫ f)) j ((inv₂ u) ((inv₂ f) (G))) i).IsLisse :=
  smoothPair_adicShriek_isLisse B (Spec.algebraMap L A) cop f u z outside j _
    (SmallEtale.LAdicSheaf.IsLisse.inverseImage f (signedOrderAdic_isLisse (L:=L) ι ψ r w unit two x B hA)) i
end Signed

end DimensionGrowth.Fourier
