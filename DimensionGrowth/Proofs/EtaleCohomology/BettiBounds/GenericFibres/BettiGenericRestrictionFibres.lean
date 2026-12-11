/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionSpread
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibleHomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleSupport
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportCoordinates
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.BaseChangeCompactification
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleDerivedBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ProperBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModules
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModulesConstantRing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.CompactSupportGeometricVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.ConstructibleBigSiteIndependence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleStalkFrameworkBridge
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleAbelianStalkBaseChange

/-! Specialization on the small étale site used by the cohomology of
the affine sections. All selected degrees of the compact direct image
of a torsion constructible complex can specialize on one flag. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

local notation "Ab" => AddCommGrpCat.{1}
variable {r : ℕ} {Ω : Type} [Field Ω] [Infinite Ω]
variable (k : Type) [Field k] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
local notation "T" => PrimeSpectrum (MvPolynomial (Index r) Ω)
local notation "S" => Spec (CommRingCat.of (MvPolynomial (Index r) Ω))
variable (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ]
local notation "forgetM" Y:arg => etaleModuleForgetAb.{0,0} Λ Y
local notation "pullM" f:arg => etaleModuleInverseImage.{0,0} Λ f

/-- A single geometric stalk detects whether its underlying point belongs
to the small étale support, independently of the geometric point above it. -/
theorem notMem_smallSupport_iff {Y : Scheme.{0}} (G : Sheaf Y.smallEtaleTopology Ab)
    (s : GeometricPoint Y) (y : Y) (hy : s.LiesOver y) :
    y ∉ smallEtaleSupport G ↔ IsZero ((smallEtaleStalkAb s.hom).obj G) := by
  classical
  let B := BigEtaleSite.containing Y
  let h := BigEtaleSite.contains_containing Y
  let e := SmallEtale.sheafEquiv B Y h Ab
  let F := e.inverse.obj G
  have z (t : GeometricPoint Y) (ht : t.LiesOver y) :
      y ∉ supportSheaf B Y h F ↔ IsZero ((smallEtaleStalkAb t.hom).obj G) :=
    (((mem_supportSheaf_iff B Y h F t y ht).not.trans not_not).trans
      (isZero_etaleStalk_ulift_iff B Y h F t)).trans
      (((smallEtaleStalkAb_sheafEquiv_obj_iso B ⟨Y,h⟩ t F).symm ≪≫
        (smallEtaleStalkAb t.hom).mapIso (e.counitIso.app G)).isZero_iff)
  constructor
  · intro h'
    by_contra live
    exact h' ⟨s,hy,live⟩
  · rintro hs ⟨t,ht,live⟩
    exact live ((z t ht).1 ((z s hy).2 hs))

/-- The morphism from the coefficient field selecting the flag with these
entries, including its intercepts. -/
def parameterMap (x : Index r → Ω) : Spec (.of Ω) ⟶ S :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval x))

omit [Infinite Ω] in
theorem parameterMap_apply (x : Index r → Ω) (p : Spec (.of Ω)) :
    parameterMap x p = parameterPoint x := by
  apply PrimeSpectrum.ext
  change p.asIdeal.comap _ = RingHom.ker _
  rw [p.asIdeal.eq_bot_of_prime]
  rfl

omit [Infinite Ω] [IsNoetherianRing Λ] in
private theorem parameterPull_zero (x : Index r → Ω) (M : EtaleModules.{0,0} Λ S)
    (outside : parameterPoint x ∉ smallEtaleSupport ((forgetM S).obj M)) :
    IsZero ((pullM (parameterMap x)).obj M) := by
  let f := parameterMap x
  let A := (pullM f).obj M
  have z : IsZero ((forgetM (Spec (.of Ω))).obj A) := isZero_of_forall_isZero_smallEtaleStalkAb _ fun s ↦ by
    let G := (forgetM S).obj M
    have z' := (notMem_smallSupport_iff G (s.map f) _ (parameterMap_apply x _)).1 outside
    let e := (smallEtaleStalkAb s.hom).mapIso ((etaleModuleForgetInverseImageIso.{0,0} Λ f).app M).symm
    let cmp := Adjunction.leftAdjointUniq (etaleAbelianInverseImageDirectImageAdj.{0,0} f) (smallEtaleAdjunctionAb f)
    exact z'.of_iso (e ≪≫ (smallEtaleStalkAb s.hom).mapIso (cmp.app G) ≪≫ (smallEtaleStalkPullbackAbIso f s.hom).app G)
  apply (IsZero.iff_id_eq_zero _).2
  apply (forgetM (Spec (.of Ω))).map_injective
  exact z.eq_of_src _ _

/-- If the geometric generic stalk is zero for each of finitely many
constructible small-site modules, every selected inverse image is the
zero sheaf over a common geometric flag defined over a finite extension. -/
theorem exists_regular_flag_with_zero_pullbacks {I : Type*} [Finite I]
    (F : I → EtaleModules.{0,0} Λ S) (hc : ∀ i, IsConstructibleEtaleModule Λ (F i))
    (η : T) (hη : η ∈ genericPoints T) (p : GeometricPoint S) (hp : p.LiesOver η)
    (hv : ∀ i, IsZero ((smallEtaleStalkAb p.hom).obj ((forgetM S).obj (F i)))) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ ∃ x : Index r → L,
      (∀ i, IsZero ((pullM (parameterMap fun a ↦ (x a : Ω))).obj (F i))) ∧
      ∀ t, (pivot x t).det ≠ 0 := by
  let bad : I → Set T := fun i ↦ smallEtaleSupport ((forgetM S).obj (F i))
  have cons : ∀ i, IsConstructible (bad i) := fun i ↦ Fourier.constructibleModule_smallSupport Λ _ (hc i)
  obtain ⟨L,fd,x,hx,reg⟩ := exists_regular_flag_avoiding k bad cons η hη
    (fun i ↦ (notMem_smallSupport_iff _ p η hp).2 (hv i))
  exact ⟨L,fd,x,fun i ↦ parameterPull_zero Λ _ _ (hx i),reg⟩

local notation "H" n:arg => DerivedCategory.Plus.homologyFunctor _ n

omit [IsNoetherianRing Λ] in
/-- The compactly supported cohomology sheaf of the geometric fibre is the
inverse image of the corresponding cohomology sheaf of the compact direct image. -/
theorem nonempty_compactFibreHomologyIso {X Y Z : Scheme.{0}} (f : X ⟶ Y) (j : CompactificationOf (Over.mk f))
    (g : Z ⟶ Y) (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ X)) (tor : isTorsionPlus Λ X K) (n : ℤ) :
    Nonempty (((H n).obj ((derivedLowerShriek.{0,0} (pullback.snd f g)
        (j.baseChange (IsPullback.of_hasPullback f g)) Λ).obj
      ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (pullback.fst f g)).obj K))) ≅
    (pullM g).obj ((H n).obj ((derivedLowerShriek.{0,0} f j Λ).obj K))) := by
  let sq := IsPullback.of_hasPullback f g
  have := isIso_derivedLowerShriekBaseChange_app Λ sq j K tor
  let e := (nonempty_homology_etaleModuleDerivedInverseImagePlus_iso Λ g
    ((derivedLowerShriek.{0,0} f j Λ).obj K) n).some
  exact ⟨(H n).mapIso (asIso ((derivedLowerShriekBaseChange.{0,0} Λ sq j).app K)).symm ≪≫ e⟩

omit [IsNoetherianRing Λ] in
theorem stalk_zero_of_inverseImage_zero {Y : Scheme.{0}} (p : GeometricPoint Y)
    (M : EtaleModules.{0,0} Λ Y) (z : IsZero ((pullM p.hom).obj M)) :
    IsZero ((smallEtaleStalkAb p.hom).obj ((forgetM Y).obj M)) := by
  let s := 𝟙 (Spec (.of p.residueField))
  let A := (smallEtaleStalkAb s).mapIso ((etaleModuleForgetInverseImageIso.{0,0} Λ p.hom).app M).symm
  let cmp := Adjunction.leftAdjointUniq (etaleAbelianInverseImageDirectImageAdj.{0,0} p.hom)
    (smallEtaleAdjunctionAb p.hom)
  let G := (forgetM Y).obj M
  have z' := (smallEtaleStalkAb s).map_isZero ((forgetM (Spec (.of p.residueField))).map_isZero z)
  simpa [s] using z'.of_iso (A ≪≫ (smallEtaleStalkAb s).mapIso (cmp.app G) ≪≫
    (smallEtaleStalkPullbackAbIso p.hom s).app G).symm

/-- The actual compact fibre cohomology sheaf in degree `n`, for a complex
on a separated family admitting the chosen compactification. -/
abbrev compactFibreHomology {X Y Z : Scheme.{0}} (f : X ⟶ Y) (j : CompactificationOf (Over.mk f))
    (g : Z ⟶ Y) (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ X)) (n : ℤ) :=
  (H n).obj ((derivedLowerShriek.{0,0} (pullback.snd f g) (j.baseChange (IsPullback.of_hasPullback f g)) Λ).obj
    ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (pullback.fst f g)).obj K))

/-- For a constructible torsion complex on a separated finitely presented
family of flags, vanishing of the compact fibre cohomology sheaves in a finite
set of degrees at a geometric generic point implies their simultaneous vanishing
on a single geometric flag with all coefficients in one finite extension. -/
theorem exists_regular_flag_with_zero_compact_fibres (B : BigEtaleSite.{0}) (hS : B.Contains S)
    (X : B.Scheme) (f : X.obj ⟶ S) [IsSeparated f] [LocallyOfFinitePresentation f] [QuasiCompact f]
    (j : CompactificationOf (Over.mk f)) (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ X.obj))
    (hc : ∀ n : ℤ, IsBigSiteConstructibleEtaleModule B X Λ ((H n).obj K))
    (tor : isTorsionPlus Λ X.obj K) {I : Type*} [Finite I] (deg : I → ℤ)
    (η : T) (hη : η ∈ genericPoints T) (p : GeometricPoint S) (hp : p.LiesOver η)
    (hv : ∀ i, IsZero (compactFibreHomology Λ f j p.hom K (deg i))) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ ∃ x : Index r → L,
      (∀ i, IsZero (compactFibreHomology Λ f j (parameterMap fun a ↦ (x a : Ω)) K (deg i))) ∧
      ∀ t, (pivot x t).det ≠ 0 := by
  let F := fun i ↦ (H (deg i)).obj ((derivedLowerShriek.{0,0} f j Λ).obj K)
  have cons (i : I) : IsConstructibleEtaleModule Λ (F i) := by
    apply (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B hS _).2
    exact (isConstructibleEtaleModule_homology_derivedLowerShriek_of_isConstructible B
      (X := X) (Y := B.obj S hS) f j Λ).1 K (fun n ↦ ⟨hc n,tor n⟩) (deg i)
  have gen (i : I) : IsZero ((smallEtaleStalkAb p.hom).obj ((forgetM S).obj (F i))) :=
    stalk_zero_of_inverseImage_zero Λ p (F i) ((hv i).of_iso (nonempty_compactFibreHomologyIso Λ f j p.hom K tor (deg i)).some.symm)
  obtain ⟨L,fd,x,z,reg⟩ := exists_regular_flag_with_zero_pullbacks k Λ F cons η hη p hp gen
  exact ⟨L,fd,x,fun i ↦ (z i).of_iso (nonempty_compactFibreHomologyIso Λ f j _ K tor (deg i)).some,reg⟩

/-- Compact cohomology over the residue field of the chosen flag. -/
abbrev compactFibreGroup {A : Type} [Field A] {X Y : Scheme.{0}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f))
    (g : Spec (.of A) ⟶ Y) (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ X)) (n : ℤ) :=
  (compactlySupportedCohomologyGroup.{0,0} A (pullback.snd f g)
    (j.baseChange (IsPullback.of_hasPullback f g)) Λ n).obj
      ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (pullback.fst f g)).obj K)

omit [IsNoetherianRing Λ] in
theorem compactFibreGroup_zero_iff {A : Type} [Field A] [IsSepClosed A] {X Y : Scheme.{0}}
    (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f))
    (g : Spec (.of A) ⟶ Y) (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ X)) (n : ℤ) :
    IsZero (compactFibreGroup Λ f j g K n) ↔ IsZero (compactFibreHomology Λ f j g K n) := by
  have : HasLimitsOfSize.{0,0} (ModuleCat.{1} Λ) := ModuleCat.hasLimitsOfSize.{0,0,1}
  have : HasSheafify (Spec (.of A)).smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafify_etaleModules_fourierKernel Λ _
  have := isEquivalence_globalSections_of_isSepClosed A (ModuleCat.{1} Λ)
  let G := etaleModuleGlobalSections.{0,0} Λ (Spec (.of A))
  let R := (derivedLowerShriek.{0,0} (pullback.snd f g) (j.baseChange (IsPullback.of_hasPullback f g)) Λ).obj
    ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (pullback.fst f g)).obj K)
  let e := (Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso G n).app R
  constructor
  · intro z
    have h := z.of_iso e.symm
    apply (IsZero.iff_id_eq_zero _).2
    apply G.map_injective
    exact h.eq_of_src _ _
  · intro z
    exact (G.map_isZero z).of_iso e

/-- Compact cohomology in a finite collection of degrees vanishes on one
regular flag defined over a finite subextension as soon as it vanishes on
the geometric generic fibre of the constructible torsion family. -/
theorem exists_regular_flag_with_zero_compact_groups [IsSepClosed Ω]
    (B : BigEtaleSite.{0}) (hS : B.Contains S) (X : B.Scheme) (f : X.obj ⟶ S)
    [IsSeparated f] [LocallyOfFinitePresentation f] [QuasiCompact f]
    (j : CompactificationOf (Over.mk f)) (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ X.obj))
    (hc : ∀ n : ℤ, IsBigSiteConstructibleEtaleModule B X Λ ((H n).obj K)) (tor : isTorsionPlus Λ X.obj K)
    {I : Type*} [Finite I] (deg : I → ℤ)
    (η : T) (hη : η ∈ genericPoints T) (p : GeometricPoint S) (hp : p.LiesOver η)
    (hv : ∀ i, IsZero (compactFibreGroup Λ f j p.hom K (deg i))) :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ ∃ x : Index r → L,
      (∀ i, IsZero (compactFibreGroup Λ f j (parameterMap fun a ↦ (x a : Ω)) K (deg i))) ∧
      ∀ t, (pivot x t).det ≠ 0 := by
  obtain ⟨L,fd,x,z,reg⟩ := exists_regular_flag_with_zero_compact_fibres k Λ B hS X f j K hc tor deg η hη p hp
    (fun i ↦ (compactFibreGroup_zero_iff Λ f j p.hom K (deg i)).1 (hv i))
  exact ⟨L,fd,x,fun i ↦ (compactFibreGroup_zero_iff Λ f j _ K (deg i)).2 (z i),reg⟩

end DimensionGrowth.BettiPhaseGraph.GenericFlag
