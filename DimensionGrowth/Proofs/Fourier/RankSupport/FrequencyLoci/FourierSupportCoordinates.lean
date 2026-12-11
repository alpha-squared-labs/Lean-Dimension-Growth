/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineDirectImageSupport
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierKernelUpperSupport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModules
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveMarkedIdealIncidence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.TrdegSupportVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.StalkLocus
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleStalkFrameworkBridge
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.CoefficientHypotheses
import StacksFrontier.Topology.Spectral.ConstructiblyClosedStable
import StacksFrontier.Topology.Spectral.QuasiCompactOpenInter
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-! An affine dimension bound for the rational points of a constructible spectral support, from
its transcendence degree. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {m : ℕ}
local notation "V" => Spec (CommRingCat.of (Poly k m))
local notation "π" => fourierVectorBase k m
local notation "P" w:arg => CurveMarkedIdeal.parameterPoint (MvPolynomial.aeval w : Poly k m →ₐ[k] k)

/-- The closure of a constructible support of bounded point dimension has
the same upper dimension bound on the finite-type vector space. -/
theorem constructibleSupport_closure_dimension (T : Set (V))
    (cons : IsConstructible T) (d : ℕ) (bound : T ⊆ Scheme.trdegLESet k (π) d) :
    topologicalKrullDim (closure T) ≤ d := by
  have : LocallyOfFiniteType (π) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  apply topologicalKrullDim_le_of_forall_closure isClosed_closure
  intro x hx
  obtain ⟨y,hy,sp⟩ := mem_closure_iff_exists_specializes_of_isClosed_constructibleTopology
    (SpectralSubset.isClosed_constructibleTopology_of_isConstructible T cons) hx
  have h := Scheme.stableUnderSpecialization_trdegLESet k (π) d sp (bound hy)
  rw [topologicalKrullDim_closure_singleton_eq_trdeg k (V) (π) x]
  change residueTrdeg k (π) x ≤ d at h
  exact_mod_cast (Cardinal.toENat_le_natCast.mpr h)

/-- Every set of geometric frequencies whose evaluation primes lie in a
constructible support inherits its dimension bound on affine coordinates. -/
theorem constructibleSupport_affineDim (W : Set (Vec k m)) (T : Set (V))
    (cons : IsConstructible T) (d : ℕ) (bound : T ⊆ Scheme.trdegLESet k (π) d)
    (inside : ∀ w ∈ W, (P w) ∈ T) : affineDim W ≤ d := by
  let I := MvPolynomial.vanishingIdeal k W
  let J := PrimeSpectrum.vanishingIdeal T
  have sub : J ≤ I := by
    intro f hf w hw
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hf _ (inside w hw)
  let q := Ideal.Quotient.mk I
  have lands (x : PrimeSpectrum (Poly k m ⧸ I)) : PrimeSpectrum.comap q x ∈ closure T := by
    rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    apply PrimeSpectrum.zeroLocus_anti_mono_ideal sub
    have rangeEq := range_comap_of_surjective _ q Ideal.Quotient.mk_surjective
    change Set.range (PrimeSpectrum.comap q) = PrimeSpectrum.zeroLocus (RingHom.ker (Ideal.Quotient.mk I)) at rangeEq
    rw [Ideal.mk_ker] at rangeEq
    exact rangeEq ▸ (show PrimeSpectrum.comap q x ∈ Set.range (PrimeSpectrum.comap q) from ⟨x,rfl⟩)
  let a : PrimeSpectrum (Poly k m ⧸ I) → closure T := fun x ↦ ⟨PrimeSpectrum.comap q x,lands x⟩
  have emb : IsInducing a := IsInducing.subtypeVal.of_comp_iff.mp
    (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ q Ideal.Quotient.mk_surjective).isInducing
  change ringKrullDim (Poly k m ⧸ I) ≤ d
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact emb.topologicalKrullDim_le.trans (constructibleSupport_closure_dimension T cons d bound)

variable (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ]
attribute [local instance] HasDerivedCategory.standard

/-- The support of the underlying abelian sheaf of a constructible module
on the original small site is constructible in the scheme topology. -/
theorem constructibleModule_smallSupport {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
    (M : EtaleModules.{0,0} Λ X) (co : IsConstructibleEtaleModule Λ M) :
    IsConstructible (smallEtaleSupport ((etaleModuleForgetAb.{0,0} Λ X).obj M)) := by
  let B := BigEtaleSite.containing X
  let hX := BigEtaleSite.contains_containing X
  let X' := B.obj X hX
  have : CompactSpace X'.obj := ‹CompactSpace X›
  have : QuasiSeparatedSpace X'.obj := ‹QuasiSeparatedSpace X›
  let F := (etaleModuleToBoundedSite Λ B hX).obj M
  let := SmallEtale.hasWeakSheafify_over_moduleCat.{0,0,0} B Λ
  let := SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat.{0,0,0} B Λ
  let A := forget₂ (ModuleCat.{1} Λ) AddCommGrpCat.{1}
  have : PreservesColimits A := ModuleCat.forget₂PreservesColimitsOfSize.{1,0,1,1} Λ
  have : PreservesFilteredColimitsOfSize.{1,1} (forget (ModuleCat.{1} Λ)) :=
    comp_preservesFilteredColimits A (forget AddCommGrpCat.{1})
  have (Z : B.Scheme) (W : SmallEtale B Z.obj Z.property) :
      ((SmallEtale.topology B Z.obj Z.property).over W).WEqualsLocallyBijective (ModuleCat.{1} Λ) :=
    Stacks.ConstantSheaf.wEqualsLocallyBijective_moduleCat.{0,1,0,0} _ Λ
  have c := isConstructible_support_moduleSheaf.{1,0,0} B X' Λ F co
  convert c using 1
  ext x
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  apply not_congr
  let e₀ := SmallEtale.sheafEquiv B X hX AddCommGrpCat.{1}
  let U := (etaleModuleForgetAb.{0,0} Λ X).obj M
  let e : A.obj (etaleStalk B X hX t F.obj) ≅ (smallEtaleStalkAb t.hom).obj U :=
    preservesColimitIso A _ ≪≫ (smallEtaleStalkAb_sheafEquiv_obj_iso B X' t (e₀.inverse.obj U)).symm ≪≫
    (smallEtaleStalkAb t.hom).mapIso (e₀.counitIso.app U)
  constructor
  · intro z
    exact ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.isZero_iff_subsingleton.mp (z.of_iso e))
  · intro z
    exact ((forget₂ (ModuleCat.{1} Λ) AddCommGrpCat.{1}).map_isZero z).of_iso e.symm

/-- The signed upper support condition bounds the affine dimension of any set of rational
frequencies with nonzero geometric degree-`i` stalk by `t-i` when the cohomology sheaf is
constructible. -/
theorem etaleUpperSupport_affineDim (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ (V)))
    (t i : ℤ) (upper : etaleUpperSupport k Λ (π) M t)
    (co : IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor _ i).obj M))
    (W : Set (Vec k m))
    (inside : ∀ w ∈ W, (P w) ∈ smallEtaleSupport ((etaleModuleForgetAb.{0,0} Λ (V)).obj
      ((DerivedCategory.Plus.homologyFunctor _ i).obj M))) : dimAtMost W (t-i) := by
  let N := (DerivedCategory.Plus.homologyFunctor _ i).obj M
  let T := smallEtaleSupport ((etaleModuleForgetAb.{0,0} Λ (V)).obj N)
  by_cases neg : t-i < 0
  · apply Or.inl
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨p,_,live⟩ := inside w hw
    exact live (upper i p 0 (by simp) (by omega))
  let d := (t-i).toNat
  have hd : (d:ℤ) = t-i := by dsimp [d]; omega
  rw [← hd]
  apply dimAtMost_of_affineDim_le
  refine constructibleSupport_affineDim W T (constructibleModule_smallSupport Λ N co) d ?_ inside
  rintro y ⟨p,rfl,live⟩
  change residueTrdeg k (π) (p.hom default) ≤ d
  by_contra h
  have gt := Cardinal.natCast_add_one_le_iff.mpr (lt_of_not_ge h)
  exact live (upper i p (d+1) (by exact_mod_cast gt) (by omega))

omit [IsNoetherianRing Λ] in
/-- A nonzero module of sections of the inverse image at an actual frequency
places its evaluation prime in the small-site stalk support. -/
theorem frequencyPoint_mem_support (N : EtaleModules.{0,0} Λ (V)) (w : Vec k m)
    (live : ¬ IsZero ((etaleModuleGlobalSections.{0,0} Λ (Spec (.of k))).obj
      ((etaleModuleInverseImage.{0,0} Λ (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) w).toRingHom))).obj N))) :
    (P w) ∈ smallEtaleSupport ((etaleModuleForgetAb.{0,0} Λ (V)).obj N) := by
  let f := Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) w).toRingHom)
  let A := (etaleModuleInverseImage.{0,0} Λ f).obj N
  let U := etaleModuleForgetAb.{0,0} Λ (Spec (.of k))
  have point (x : Spec (.of k)) : f x = (P w) := by
    apply PrimeSpectrum.ext
    change x.asIdeal.comap _ = RingHom.ker _
    rw [x.asIdeal.eq_bot_of_prime]
    rfl
  by_contra out
  have zero : IsZero (U.obj A) := isZero_of_forall_isZero_smallEtaleStalkAb _ fun s ↦
    stalk_pullback_zero Λ f s N (by
      by_contra nz
      exact out ⟨s.map f, point _, nz⟩)
  have z : IsZero A := by
    apply (IsZero.iff_id_eq_zero _).2
    apply U.map_injective
    exact zero.eq_of_src _ _
  exact live ((etaleModuleGlobalSections.{0,0} Λ (Spec (.of k))).map_isZero z)

end DimensionGrowth.Fourier
