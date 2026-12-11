/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseFiniteDescent
public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseThreeSpaceAlteration
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.RightDerivedConstantUnitBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.EtaleBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedGeometricStalkSections
import StacksFrontier.AlgebraicGeometry.Properties.Serre
import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.DimensionOne
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoStandardClasses
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.ConnectedRelativeDimension
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth

/-! The singular locus of the finite normalization is the only locus on
which first direct-image finiteness with constant residue coefficients needs
to be checked. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Λ" => ZMod ℓ
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (Λ) f
local notation "U₀" T:arg => unitSheaf (X := T) ℓ

/-- All ordinary higher direct images of the unit residue sheaf commute
with restriction to an open in the target, as sheaves of modules. -/
def openBaseChange_residueUnit {X Y S T : Scheme.{0}} (f : S ⟶ X)
    (u : Y ⟶ X) [IsOpenImmersion u] (b : T ⟶ S) (h : T ⟶ Y)
    (sq : IsPullback b h f u) (q : ℕ) :
    (I u).obj (((D f).rightDerived q).obj (U₀ S)) ≅
      ((D h).rightDerived q).obj (U₀ T) := by
  let M := AddCommGrpCat.of (ULift.{1} (Λ))
  let F := (constantSheaf S.smallEtaleTopology AddCommGrpCat.{1}).obj M
  let bc := (higherBaseChangeMapAb u f h b sq.flip.w q).app F
  have : IsIso bc := isIso_higherBaseChangeMapAb_app_of_isOpenImmersion sq.flip q F
  apply (Stacks.ArtinSchreier.etaleModuleForgetZModFullyFaithful Y ℓ).preimageIso
  exact ((etaleModuleForgetInverseImageIso.{0,0} (Λ) u).app _).symm ≪≫
    (etaleAbelianInverseImage.{0,0} u).mapIso (rightDerivedConstantUnitForgetIso f q (Λ)) ≪≫
    ((smallEtalePullbackAbIsoEtaleAbelianInverseImage u).app _).symm ≪≫
    asIso bc ≪≫ (((smallEtalePushforwardAb h).rightDerived q).mapIso ((smallEtalePullbackAbIsoEtaleAbelianInverseImage b).app F ≪≫
      (etaleAbelianInverseImageConstantIso.{0,0} b).app M)) ≪≫
    (rightDerivedConstantUnitForgetIso h q (Λ)).symm

variable (k : Type) [Field k] [IsAlgClosed k] (hi : IsUnit (ℓ : k))
include hi in
/-- For an arbitrary open of an integral variety, the original ordinary R¹
is constructible on every smooth affine chart of the ambient variety. -/
theorem firstResidue_restrict_smoothAffine {S X : Scheme.{0}} [Nonempty S] [IsIntegral X]
    (j : S ⟶ X) [IsOpenImmersion j] {A : Type} [CommRing A] [IsNoetherianRing A]
    [Nonempty (Spec (.of A))] (u : Spec (.of A) ⟶ X) [IsOpenImmersion u]
    (p : Spec (.of A) ⟶ Spec (.of k)) [Smooth p] :
    IsConstructibleEtaleModule (Λ) ((I u).obj (((D j).rightDerived 1).obj (U₀ S))) := by
  have : IsIntegral (Spec (.of A)) := isIntegral_of_isOpenImmersion u
  obtain ⟨n,sm⟩ := exists_smoothOfRelativeDimension_of_connectedSpace p
  let h := pullback.snd j u
  have : IsOpenImmersion h := inferInstanceAs (IsOpenImmersion (pullback.snd j u))
  have ne := nonempty_preirreducible_inter j.isOpenMap.isOpen_range u.isOpenMap.isOpen_range
    (Set.range_nonempty _) (Set.range_nonempty _)
  obtain ⟨_,⟨s,rfl⟩,a⟩ := ne
  have inrange : s ∈ Set.range (pullback.fst j u) := by
    rw [IsOpenImmersion.range_pullbackFst]; exact a
  obtain ⟨z,-⟩ := inrange
  have : Nonempty (pullback j u).carrier := ⟨z⟩
  apply (IsConstructibleEtaleModule (X := Spec (.of A)) (Λ)).prop_of_iso
    (openBaseChange_residueUnit ℓ j u _ _ (IsPullback.of_hasPullback _ _) 1).symm
  let W := h.opensRange
  let e := h.isoOpensRange.hom
  have : Nonempty W.toScheme := (Set.range_nonempty (f := h.base)).to_subtype
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal (Spec (.of A)) := isNormal_of_smooth p
  have : IsNormal W.toScheme := isNormal_of_smooth W.ι
  have : IsIso e := h.isoOpensRange.isIso_hom
  let cmp := finitePrefix_rightDerivedDirectImageIso (Λ) e W.ι (U₀ (pullback j u)) 1 ≪≫
    ((D W.ι).rightDerived 1).mapIso (denseResidueUnitIso ℓ e)
  have he : e ≫ W.ι = h := h.isoOpensRange_hom_ι
  change IsConstructibleEtaleModule (Λ) (((D h).rightDerived 1).obj (U₀ (pullback j u)))
  rw [←he]
  apply (IsConstructibleEtaleModule (X := Spec (.of A)) (Λ)).prop_of_iso cmp.symm
  simpa only [Category.comp_id] using
    smoothProperModel_open_firstResidue k ℓ hi p (𝟙 (Spec (.of A))) n W (Set.range_nonempty _)

include hi in
/-- Finiteness of ordinary R¹ on an integral variety is equivalent to
finiteness of its inverse image on the singular locus for a dense open
and constant residue coefficients. -/
theorem firstResidue_constructible_iff_singularLocus {S X Z : Scheme.{0}} [Nonempty S]
    [IsIntegral X] [IsNoetherian X] (j : S ⟶ X) [IsOpenImmersion j]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (i : Z ⟶ X) [IsClosedImmersion i]
    (range : Set.range i.base = singularLocus X) :
    IsConstructibleEtaleModule (Λ) (((D j).rightDerived 1).obj (U₀ S)) ↔
      IsConstructibleEtaleModule (Λ) ((I i).obj (((D j).rightDerived 1).obj (U₀ S))) := by
  let F := ((D j).rightDerived 1).obj (U₀ S)
  constructor
  · exact isConstructibleEtaleModule_etaleModuleInverseImage (Λ) i F
  · intro h
    have : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian
    let O : X.Opens := ⟨regularLocus X,
      (Scheme.isJ2_of_locallyOfFiniteType_over_field k p).isOpen_regularLocus (𝟙 X)⟩
    have : CompactSpace O.toScheme := isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
    have localReg : IsLocallyNoetherian O.toScheme ∧
        ∀ y : O.toScheme, IsRegularLocalRing (O.toScheme.presheaf.stalk y) :=
      ⟨isLocallyNoetherian_of_isOpenImmersion O.ι, fun y ↦ (mem_regularLocus_opens_iff O y).mpr y.property⟩
    have reg : IsRegular O.toScheme := ((isRegular_tfae O.toScheme).out 1 2).mpr localReg
    have : Smooth (O.ι ≫ p) := smooth_of_isRegular_over_perfectField _ reg
    have closed : Set.range O.ι.base = (Set.range i.base)ᶜ := by
      rw [O.range_ι,range]; exact (compl_compl _).symm
    apply isConstructibleEtaleModule_of_isOpenImmersion_of_isClosedImmersion (Λ) F O.ι i closed _ h
    let Q := IsConstructibleEtaleModule (X := O.toScheme) (Λ)
    apply Q.prop_of_iso ((etaleModuleInverseImageRestrictionIso.{0,0} (Λ) O.ι).app F)
    choose A u ou cover _ using fun x : O.toScheme ↦
      Scheme.exists_affine_mem_range_and_range_subset (U := ⊤) (show x ∈ (⊤ : O.toScheme.Opens) from trivial)
    have cov : ⋃ x, Set.range (u x).base = Set.univ := Set.eq_univ_of_forall (fun x ↦ Set.mem_iUnion.mpr ⟨x,cover x⟩)
    apply (isConstructibleEtaleModule_iff_forall_etaleModuleRestriction (Λ) _ (fun x ↦ Spec (A x)) u cov).mpr
    intro x
    have : Nonempty (Spec (A x)) := (cover x).elim fun y _ ↦ ⟨y⟩
    have : IsLocallyNoetherian (Spec (A x)) := isLocallyNoetherian_of_isOpenImmersion (u x ≫ O.ι)
    have : IsNoetherianRing (A x) := isLocallyNoetherian_Spec.mp inferInstance
    let g := u x ≫ O.ι
    let q := u x ≫ O.ι ≫ p
    have : IsOpenImmersion g := inferInstanceAs (IsOpenImmersion (u x ≫ O.ι))
    have : Smooth q := inferInstanceAs (Smooth (u x ≫ O.ι ≫ p))
    exact (IsConstructibleEtaleModule (X := Spec (A x)) (Λ)).prop_of_iso
      ((etaleModuleInverseImageCompIso.{0,0} (Λ) (u x) O.ι).app F ≪≫
        (etaleModuleInverseImageRestrictionIso.{0,0} (Λ) (u x)).app ((I O.ι).obj F))
      (firstResidue_restrict_smoothAffine ℓ k hi j g q)

local notation "V" m:arg => Spec (.of (MvPolynomial (Fin m) k))

/-- The condition is expressed on the singular locus of the actual
relative normalization, with the original open in that normalization. -/
def HasConstructibleSingularFirstResidue {S X : Scheme.{0}} (f : S ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] : Prop :=
  ∃ (Z : Scheme.{0}) (i : Z ⟶ f.normalization), IsClosedImmersion i ∧
    Set.range i.base = singularLocus f.normalization ∧
      IsConstructibleEtaleModule (Λ) ((I i).obj
        (((D f.toNormalization).rightDerived 1).obj (U₀ S)))

include hi in
/-- A connected finite étale cover of a vector-space open only needs a
finiteness check on the singular locus of its finite normalization. -/
theorem vectorOpen_coverFirstResidue_of_normalizationSingularLocus (m : ℕ) (W : (V m).Opens)
    {S : Scheme.{0}} [ConnectedSpace S] (v : S ⟶ W.toScheme) [IsFinite v] [Etale v]
    (sing : HasConstructibleSingularFirstResidue ℓ (v ≫ W.ι)) :
    IsConstructibleEtaleModule (Λ) (((D (v ≫ W.ι)).rightDerived 1).obj (U₀ S)) := by
  let f := v ≫ W.ι
  let p := fourierVectorBase k m
  have : LocallyOfFiniteType p := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : IsNormal (V m) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal W.toScheme := isNormal_of_smooth W.ι
  have : IsNormal S := isNormal_of_smooth v
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace v
  have : IsNoetherian S := ⟨⟩
  have : IsIntegral S := Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal
  have : IsNormal f.normalization := isNormal_normalization f (finite_irreducibleComponents_of_isCompact _)
  have : IsFinite f.fromNormalization := isFinite_fromNormalization_of_locallyOfFiniteType_over_field k p (f ≫ p) f rfl
  have : IsOpenImmersion f.toNormalization := (isOpenImmersion_toNormalization_and_isIntegralHom_fromNormalization f).1
  have : IsLocallyNoetherian f.normalization := LocallyOfFiniteType.isLocallyNoetherian f.fromNormalization
  have : CompactSpace f.normalization.carrier := QuasiCompact.compactSpace_of_compactSpace f.fromNormalization
  have : IsNoetherian f.normalization := ⟨⟩
  have : IrreducibleSpace f.normalization := irreducibleSpace_of_denseRange f.toNormalization.continuous
    (inferInstance : IsDominant f.toNormalization).denseRange
  have : IsReduced f.normalization := isReduced_of_isNormal _
  have : IsIntegral f.normalization := isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨Z,i,ci,rng,loc⟩ := sing
  have h := (firstResidue_constructible_iff_singularLocus ℓ k hi f.toNormalization (f.fromNormalization ≫ p) i rng).mpr loc
  have fin := directImage_constructible_of_finitePostcomposition (Λ) f.toNormalization f.fromNormalization 1 (U₀ S) h
  rwa [Scheme.Hom.toNormalization_fromNormalization] at fin

include hi in
/-- At every finite precision, the remaining three-space truncation
follows from the singular-locus tests on connected prime-to-ℓ covers of
principal opens. The test itself uses only the constant residue field in
ordinary degree one. -/
theorem hasThreeSpacePerverseTruncations_of_normalizationSingularLoci
    (test : ∀ (g : MvPolynomial (Fin 3) k), g ≠ 0 → ∀ (S : Scheme.{0})
      (v : S ⟶ (Scheme.Opens.toScheme (X:=(V 3)) (PrimeSpectrum.basicOpen g))) [IsFinite v]
      [Etale v] [ConnectedSpace S] (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank v d], ¬ ℓ ∣ d →
      HasConstructibleSingularFirstResidue ℓ (v ≫ Scheme.Opens.ι (X:=(V 3)) (PrimeSpectrum.basicOpen g)))
    (a : ℕ) : HasVectorPerverseTruncations k 3 (ZMod (ℓ^(a+1))) := by
  apply hasThreeSpacePerverseTruncations_of_basicPrimeToCovers ℓ k hi _ a
  intro g nz S v _ _ _ d _ nd
  exact vectorOpen_coverFirstResidue_of_normalizationSingularLocus ℓ k hi 3 _ v (test g nz S v d nd)

/-- A closed scheme supported on singular points of a normal threefold
has dimension at most one, including when its support is empty. -/
theorem singularLocus_dimension_le_one {Z X : Scheme.{0}} [Nonempty X] [IsLocallyNoetherian X]
    [IsNormal X] (d : topologicalKrullDim X ≤ 3) (i : Z ⟶ X) [IsClosedImmersion i]
    (sing : Set.range i.base ⊆ singularLocus X) : topologicalKrullDim Z ≤ 1 := by
  have strict : StrictMono (fun w : Z ↦ i.base w) := by
    intro a b hab
    refine lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr
      ((Scheme.le_iff_specializes.mp hab.le).map i.continuous), fun rev ↦ hab.ne ?_⟩
    exact i.isClosedEmbedding.injective
      (Specializes.antisymm (Scheme.le_iff_specializes.mp rev)
        ((Scheme.le_iff_specializes.mp hab.le).map i.continuous)).eq
  have reg := ((isNormal_iff_hasPropertySk_two_and_isRegularInCodimension_one X).mp inferInstance).2
  rw [show topologicalKrullDim Z = Order.krullDim Z from Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Z)),
    Order.krullDim_eq_iSup_height]
  apply iSup_le
  intro z
  let x := i z
  have hi : 1 < ringKrullDim (X.presheaf.stalk x) := not_le.mp (fun h ↦ sing ⟨z,rfl⟩ (reg x h))
  have cod : 2 ≤ Order.coheight x := by
    have a : (2 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := ENat.WithBot.add_one_le_iff.mpr hi
    rw [ringKrullDim_stalk_eq_coheight] at a
    exact WithBot.coe_le_coe.mp a
  have bs : (↑(Order.height x + Order.coheight x) : WithBot ℕ∞) ≤ 3 := by
    apply le_trans _ d
    rw [show topologicalKrullDim X = Order.krullDim X from Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
      Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
    exact_mod_cast le_iSup (fun t : X ↦ Order.height t + Order.coheight t) x
  have sum : Order.height x + Order.coheight x ≤ 3 := WithBot.coe_le_coe.mp bs
  have hb : Order.height x + 2 ≤ 3 := (add_le_add le_rfl cod).trans sum
  have hz : Order.height x ≤ 1 := by
    cases h : Order.height x with
    | top => simp [h] at hb
    | coe n =>
      rw [h] at hb
      exact_mod_cast (show n ≤ 1 by exact Nat.le_of_add_le_add_right (show n+2 ≤ 1+2 by exact_mod_cast hb))
  exact_mod_cast (Order.height_le_height_apply_of_strictMono (fun w : Z ↦ i.base w) strict z).trans hz

include hi in
/-- Every test in dimension three may be restricted to a reduced closed
scheme of dimension at most one. It is the singular locus of the canonical
finite normalization, even for covers with a ramification divisor. -/
theorem hasThreeSpacePerverseTruncations_of_singularCurveRestrictions
    (test : ∀ (g : MvPolynomial (Fin 3) k), g ≠ 0 → ∀ (S : Scheme.{0})
      (v : S ⟶ (Scheme.Opens.toScheme (X:=(V 3)) (PrimeSpectrum.basicOpen g))) [IsFinite v]
      [Etale v] [ConnectedSpace S] (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank v d], ¬ ℓ ∣ d →
      let f := v ≫ Scheme.Opens.ι (X:=(V 3)) (PrimeSpectrum.basicOpen g)
      ∀ (Z : Scheme.{0}) (i : Z ⟶ f.normalization) [IsClosedImmersion i] [IsReduced Z],
        Set.range i.base = singularLocus f.normalization → topologicalKrullDim Z ≤ 1 →
        IsConstructibleEtaleModule (Λ) ((I i).obj (((D f.toNormalization).rightDerived 1).obj (U₀ S))))
    (a : ℕ) : HasVectorPerverseTruncations k 3 (ZMod (ℓ^(a+1))) := by
  apply hasThreeSpacePerverseTruncations_of_normalizationSingularLoci ℓ k hi _ a
  intro g nz S v _ _ _ d _ nd
  let W : (V 3).Opens := PrimeSpectrum.basicOpen g
  let f := v ≫ W.ι
  let p := fourierVectorBase k 3
  have : SmoothOfRelativeDimension 3 p := by
    apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 3).mpr
        (Stacks.Flatness.isStandardSmoothOfRelativeDimension_mvPolynomial k 3))
  have : IsNormal (V 3) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal W.toScheme := isNormal_of_smooth W.ι
  have : IsNormal S := isNormal_of_smooth v
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian f
  have : Nonempty S.carrier := ConnectedSpace.toNonempty
  have : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace v
  have : IsNormal f.normalization := isNormal_normalization f (finite_irreducibleComponents_of_isCompact _)
  have : IsFinite f.fromNormalization :=
    isFinite_fromNormalization_of_locallyOfFiniteType_over_field k p (f ≫ p) f rfl
  have : IsLocallyNoetherian f.normalization := LocallyOfFiniteType.isLocallyNoetherian f.fromNormalization
  have : Nonempty f.normalization := Nonempty.map f.toNormalization (inferInstance : Nonempty S)
  have dim : topologicalKrullDim f.normalization ≤ 3 :=
    (topologicalKrullDim_le_of_isIntegralHom f.fromNormalization).trans_eq
      (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 3 p)
  have hopen : IsOpen (regularLocus f.normalization) :=
    (Scheme.isJ2_of_locallyOfFiniteType_over_field k (f.fromNormalization ≫ p)).isOpen_regularLocus (𝟙 _)
  let T : TopologicalSpace.Closeds f.normalization := ⟨singularLocus f.normalization, hopen.isClosed_compl⟩
  let J := Scheme.IdealSheafData.vanishingIdeal T
  have : IsReduced J.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal T
  have rng : Set.range J.subschemeι.base = singularLocus f.normalization :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal T
  exact ⟨J.subscheme,J.subschemeι,inferInstance,rng,test g nz S v d nd _ J.subschemeι rng
    (singularLocus_dimension_le_one dim J.subschemeι rng.le)⟩

end DimensionGrowth.Fourier
