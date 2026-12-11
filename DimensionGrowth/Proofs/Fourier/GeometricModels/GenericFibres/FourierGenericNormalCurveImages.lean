/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericCurveBoundaryImages
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSmoothLocus
import all DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericAffineTests
import all DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericImageInduction
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.SmoothLocus
import StacksFrontier.AlgebraicGeometry.Curves.NormalRegular
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.ConnectedRelativeDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyZeroComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI

/-! Absolute regularity above the generic point of the base for a normal
model of relative dimension at most one, and ordinary cohomology of its opens. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

/-- At a point over the base generic point all generalizations remain in
that fibre. In particular the absolute local ring has dimension at most
the dimension of the generic fibre. -/
theorem stalkDimension_le_genericFiber {X S : Scheme.{0}} [IrreducibleSpace S]
    (π : X ⟶ S) (x : X) (hx : π x = genericPoint S) :
    ringKrullDim (X.presheaf.stalk x) ≤ topologicalKrullDim (π.fiber (genericPoint S)) := by
  let u := X.fromSpecStalk x
  have h (t : Spec (X.presheaf.stalk x)) : u t ∈ π ⁻¹' {genericPoint S} := by
    have sp : u t ⤳ x := by
      change u t ∈ {y : X | y ⤳ x}
      rw [← Scheme.range_fromSpecStalk]
      exact Set.mem_range_self t
    have hs := sp.map π.continuous
    rw [hx] at hs
    exact (hs.antisymm (genericPoint_specializes _)).eq
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    IsHomeomorph.topologicalKrullDim_eq _ (π.fiberHomeo _).isHomeomorph]
  exact (u.isEmbedding.isInducing.codRestrict h).topologicalKrullDim_le

/-- For a normal proper model of a generic curve over a perfect field,
the total space is smooth over the field above one nonempty open of the
base. No geometric normality of the generic fibre is required. -/
theorem exists_baseOpen_normalCurveModel_smooth (k : Type) [Field k] [PerfectField k]
    {X S : Scheme.{0}} [IsNormal X] [IsIntegral S] (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (π : X ⟶ S) [IsProper π] (dim : topologicalKrullDim (π.fiber (genericPoint S)) ≤ 1) :
    ∃ B : S.Opens, (B : Set S).Nonempty ∧ Smooth ((π ⁻¹ᵁ B).ι ≫ π ≫ s) := by
  let p := π ≫ s
  have : LocallyOfFiniteType p := inferInstanceAs (LocallyOfFiniteType (π ≫ s))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have good (x : X) (hx : π x = genericPoint S) : x ∈ p.smoothLocus := by
    have hdim := (stalkDimension_le_genericFiber π x hx).trans dim
    let R := X.presheaf.stalk x
    let : IsDomain R := IsNormal.stalk_isDomain x
    let : IsIntegrallyClosed R := IsNormal.stalk_normal x
    let : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by exact_mod_cast hdim)
    let : Ring.DimensionLEOne R := ⟨fun hne hp ↦ hp.isMaximal_of_ne_bot hne⟩
    let : IsDedekindRing R := ⟨⟩
    have reg : IsRegularLocalRing R := IsRegularLocalRing.of_isRegularRing_of_isLocalRing _
    have ha : InfinitesimalLifting.SmoothAt p x := by
      change x ∈ {t : X | InfinitesimalLifting.SmoothAt p t}
      rw [smoothAt_locus_eq_regular_locus k p]
      exact reg
    exact Scheme.Hom.mem_smoothLocus.mpr (InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap p x ha)
  let B : S.Opens := ⟨(π '' (p.smoothLocus : Set X)ᶜ)ᶜ,
    (π.isClosedMap _ p.smoothLocus.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨B,⟨genericPoint S,fun ⟨x,hn,hx⟩ ↦ hn (good x hx)⟩,?_⟩
  let V := π ⁻¹ᵁ B
  change Smooth (V.ι ≫ p)
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  rw [←Scheme.Hom.preimage_smoothLocus_eq V.ι p]
  apply top_unique
  intro x _
  by_contra hn
  exact x.2 ⟨x.val,hn,rfl⟩

local notation "Λ" => ZMod 2
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (Λ) f
local notation "E" T:arg => unitSheaf (X := T) 2
local notation "Con" => IsConstructibleEtaleModule (Λ)

/-- Every open in a normal integral proper model of a generic curve has
simultaneously constructible ordinary direct images of its binary constant
sheaf after shrinking the integral base. -/
theorem genericCurveImages_normalProperModel (k : Type) [Field k] [IsAlgClosed k] [NeZero (2 : k)]
    {U X S : Scheme.{0}} [IsIntegral X] [IsNormal X] [IsIntegral S]
    (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (π : X ⟶ S) [IsProper π] (j : U ⟶ X) [IsOpenImmersion j]
    (dim : topologicalKrullDim (π.fiber (genericPoint S)) ≤ 1) :
    HasGenericOrdinaryImages (Λ) (𝟙 S) (j ≫ π) (E U) := by
  obtain ⟨B,nb,sm⟩ := exists_baseOpen_normalCurveModel_smooth k s π dim
  let V := π ⁻¹ᵁ B
  let W := j ⁻¹ᵁ V
  let f := π ∣_ B
  let t := j ∣_ V
  let g := j ≫ π
  have : Nonempty B.toScheme := nb.to_subtype
  have : IsIntegral B.toScheme := isIntegral_of_isOpenImmersion B.ι
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  have : IsNoetherian S := ⟨⟩
  have : TopologicalSpace.NoetherianSpace B.toScheme := B.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian B.toScheme := ⟨⟩
  have : QuasiCompact B.ι := quasiCompact_of_noetherianSpace_source B.ι
  have bc (q : ℕ) : (I B.ι).obj (((D g).rightDerived q).obj (E U)) ≅
      ((D (t ≫ f)).rightDerived q).obj (E W.toScheme) := by
    have sq := (isPullback_morphismRestrict g B).flip
    rw [show g ∣_ B = t ≫ f from morphismRestrict_comp _ _ _] at sq
    exact openBaseChange_higherDirectImage (Λ) g B.ι W.ι (t ≫ f) sq (E U) q ≪≫
      ((D (t ≫ f)).rightDerived q).mapIso ((etaleModuleInverseImageConstantIso.{0,0} (Λ) W.ι).app
        (ModuleCat.of (Λ) (ULift.{1} (Λ))))
  have : IsLocallyNoetherian V.toScheme := LocallyOfFiniteType.isLocallyNoetherian f
  by_cases nw : Nonempty W.toScheme
  · have : Nonempty V.toScheme := nw.map t
    have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
    have : IsNormal V.toScheme := isNormal_of_smooth V.ι
    have fac : f ≫ B.ι = V.ι ≫ π := morphismRestrict_ι π B
    have : Smooth (f ≫ B.ι ≫ s) := by rw [←Category.assoc,fac,Category.assoc]; exact sm
    obtain ⟨n,absSmooth⟩ := exists_smoothOfRelativeDimension_of_connectedSpace (f ≫ B.ι ≫ s)
    let O := t.opensRange
    have o : (O : Set V.toScheme).Nonempty := Set.range_nonempty _
    have d := (dimension_over_open π f V.ι B.ι fac).trans dim
    obtain ⟨C,nc,rows⟩ := genericCurveImages_smoothProperModel_open k (B.ι ≫ s) f n O o d
      (dense_sourceOpen_genericFiber f O (O.isOpen.dense o))
    let v := t.isoOpensRange.hom
    have : IsIso v := t.isoOpensRange.isIso_hom
    have : Nonempty O.toScheme := o.to_subtype
    have : IsIntegral O.toScheme := isIntegral_of_isOpenImmersion O.ι
    have : IsNormal O.toScheme := isNormal_of_smooth O.ι
    have eq : v ≫ O.ι ≫ f = t ≫ f := by rw [←Category.assoc,t.isoOpensRange_hom_ι]
    have row (q : ℕ) : ((D (t ≫ f)).rightDerived q).obj (E W.toScheme) ≅
        ((D (O.ι ≫ f)).rightDerived q).obj (E O.toScheme) := by
      rw [←eq]
      exact finitePrefix_rightDerivedDirectImageIso (Λ) v (O.ι ≫ f) (E W.toScheme) q ≪≫
        ((D (O.ι ≫ f)).rightDerived q).mapIso (denseResidueUnitIso 2 v)
    refine ⟨B.ι ''ᵁ C,nc.image B.ι,fun q ↦ ?_⟩
    change (Con) ((I (B.ι ''ᵁ C).ι).obj (((D g).rightDerived q).obj (E U)))
    have h := (Con).prop_of_iso ((I C.ι).mapIso (bc q ≪≫ row q).symm) (rows q)
    have c := constructible_on_image_open (Λ) (C.ι ≫ B.ι) _
      ((Con).prop_of_iso ((etaleModuleInverseImageCompIso (Λ) C.ι B.ι).app _).symm h)
    rwa [Scheme.Hom.opensRange_comp,C.opensRange_ι] at c
  · have : IsEmpty W.toScheme := not_nonempty_iff.mp nw
    have : (IsConstructibleEtaleModule (X := B.toScheme) (Λ)).IsSerreClass := constructibleSerre (Λ) B.toScheme
    refine ⟨B,nb,fun q ↦ (Con).prop_of_iso (bc q).symm ?_⟩
    exact (Con).prop_of_isZero (((D (t ≫ f)).rightDerived q).map_isZero (isZero_etaleModules_of_isEmpty (Λ) _ _))

end DimensionGrowth.Fourier
