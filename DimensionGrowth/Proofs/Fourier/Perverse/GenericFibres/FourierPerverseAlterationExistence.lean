/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseSingularAlterationCharts
import all DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseThreeSpaceAlteration
import all DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseSingularAlterationCharts
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen
import StacksFrontier.AlgebraicGeometry.Flatness.Applications.FiniteLocallyFreeStrictTransform
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.CurveTorsionStatementsClopen
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.LipmanTheorem
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.SingularLocusFinite
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Lipman.ExcellentStalks
import StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType
import StacksFrontier.RingTheory.Excellent.Basic

/-! Regular alteration charts for varieties smooth over singular bases. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (k : Type) [Field k] [PerfectField k]

/-- A regular alteration survives smooth pullback to an integral variety.
The pullback itself can be disconnected. A connected component above the
generic point is open and closed, regular and still dominant. -/
theorem hasRegularAlteration_of_smooth {Y X : Scheme.{0}} [IsIntegral X]
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] (g : X ⟶ Y) [Smooth g]
    (alt : HasRegularAlteration Y) : HasRegularAlteration X := by
  obtain ⟨intY,T,b,⟨pr,dom,intT,W,ne,fin⟩,reg⟩ := alt
  have : Surjective b := surjective_of_isDominant_of_isClosed_range b b.isClosedMap.isClosed_range
  let q := pullback.snd b g
  let h := pullback.fst b g ≫ b ≫ p
  have : Smooth (b ≫ p) := smooth_of_isRegular_over_perfectField _ reg
  have : Smooth h := inferInstanceAs (Smooth (pullback.fst b g ≫ b ≫ p))
  have : Surjective q := inferInstanceAs (Surjective (pullback.snd b g))
  obtain ⟨t,ht⟩ := q.surjective (genericPoint X)
  let C : (pullback b g).Opens := ⟨connectedComponent t, Stacks.Chow.isOpen_connectedComponent_of_smooth h t⟩
  have : IsIntegral C.toScheme := Stacks.Chow.isIntegral_connectedComponent_of_smooth h t _
  have : IsClosedImmersion C.ι := isClosedImmersion_ι_of_isClosed C isClosed_connectedComponent
  have domC : IsDominant (C.ι ≫ q) := by
    have ht' : genericPoint X ∈ Set.range (C.ι ≫ q).base := ⟨⟨t,mem_connectedComponent⟩,ht⟩
    refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun x ↦ ?_)⟩
    apply closure_mono (Set.singleton_subset_iff.mpr ht')
    simp
  have finiteW : IsFinite (pullback.snd b W.ι) := by
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict b W]
    infer_instance
  have finiteQ : IsFinite (q ∣_ (g ⁻¹ᵁ W)) :=
    isFinite_morphismRestrict_pullback_snd_preimage b g W
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := nonempty_preirreducible_inter g.isOpenMap.isOpen_range W.isOpen
    (Set.range_nonempty _) (Set.nonempty_coe_sort.mp ne)
  refine ⟨inferInstance,C,C.ι ≫ q,⟨inferInstance,domC,inferInstance,g ⁻¹ᵁ W,⟨⟨x,hx⟩⟩,?_⟩,
    isRegular_of_smooth_over_field (C.ι ≫ h)⟩
  rw [morphismRestrict_comp]
  infer_instance

/-- For a smooth map it suffices to alter an affine neighbourhood of the
image of the point. Shrinking upstairs restores the affine chart required
in the three-dimensional truncation criterion. -/
theorem hasLocalRegularAlteration_of_smooth {Y X : Scheme.{0}} [IsIntegral X]
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] (g : X ⟶ Y) [Smooth g] (x : X)
    (alt : HasLocalRegularAlteration Y (g x)) : HasLocalRegularAlteration X x := by
  obtain ⟨T,u,aff,ou,onChart,altT⟩ := alt
  have mem : x ∈ Set.range (pullback.fst g u) := by
    rw [IsOpenImmersion.range_pullbackFst]
    exact onChart
  obtain ⟨z,hz⟩ := mem
  obtain ⟨A,v,ov,cover,-⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (show z ∈ (⊤ : (pullback g u).Opens) from trivial)
  obtain ⟨a,ha⟩ := cover
  have : Nonempty (Spec A) := ⟨a⟩
  have : IsIntegral (Spec A) := isIntegral_of_isOpenImmersion (v ≫ pullback.fst g u)
  exact ⟨Spec A,v ≫ pullback.fst g u,inferInstance,inferInstance,
    ⟨a,by change pullback.fst g u (v a) = x; rw [ha,hz]⟩,
    hasRegularAlteration_of_smooth k (u ≫ p) (v ≫ pullback.snd g u) altT⟩

omit [PerfectField k] in
private theorem finite_of_powerSubalgebra {A : Type} [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (B : Subalgebra k A)
    (powers : ∀ a : A, ∃ n : ℕ, 0 < n ∧ a ^ n ∈ B) : Module.Finite B A := by
  have : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType k B A
  have : Algebra.IsIntegral B A := ⟨fun a ↦ by
    obtain ⟨n,hn,ha⟩ := powers a
    exact IsIntegral.of_pow hn (isIntegral_algebraMap (x := (⟨a^n,ha⟩ : B)))⟩
  exact Algebra.IsIntegral.finite

omit [PerfectField k] in
/-- A subalgebra containing a positive power of each element of a regular
affine domain admits an explicit finite regular alteration. This includes
subalgebras containing a Frobenius power in positive characteristic. -/
theorem hasRegularAlteration_of_powerSubalgebra {A : Type} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (B : Subalgebra k A)
    (powers : ∀ a : A, ∃ n : ℕ, 0 < n ∧ a ^ n ∈ B) (reg : IsRegular (Spec (.of A))) :
    HasRegularAlteration (Spec (.of B)) := by
  let π := Spec.algebraMap B A
  have := finite_of_powerSubalgebra k B powers
  have : IsFinite π := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsDominant π := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap B A)).mpr
    (by intro a ha; exact (Subtype.ext (show (a : A) = 0 from ha) : a = 0) ▸ Ideal.zero_mem _)⟩
  exact ⟨inferInstance,_,π,⟨inferInstance,inferInstance,inferInstance,⊤,
    ⟨⟨⟨⊥,Ideal.isPrime_bot⟩,trivial⟩⟩,inferInstance⟩,reg⟩

/-- A smooth integral affine chart over a Frobenius sandwich has
constructible ordinary first direct image for every nonempty open and
constant prime-to-characteristic residue coefficients. -/
theorem affine_firstResidue_of_smooth_powerSubalgebra [IsAlgClosed k] {A : Type}
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (B : Subalgebra k A)
    (powers : ∀ a : A, ∃ n : ℕ, 0 < n ∧ a ^ n ∈ B) (reg : IsRegular (Spec (.of A)))
    {X S : Scheme.{0}} [IsAffine X] [IsIntegral X] [IsNormal X] [Nonempty S]
    (g : X ⟶ Spec (.of B)) [Smooth g] (j : S ⟶ X) [IsOpenImmersion j]
    (ℓ : ℕ) [Fact ℓ.Prime] (hi : IsUnit (ℓ : k)) :
    IsConstructibleEtaleModule (ZMod ℓ) (((etaleModuleDirectImage.{0,0} (ZMod ℓ) j).rightDerived 1).obj
      (unitSheaf (X := S) ℓ)) := by
  have := finite_of_powerSubalgebra k B powers
  have : Algebra.FiniteType k B := ⟨fg_of_fg_of_fg k B A Algebra.FiniteType.out Module.Finite.fg_top
    Subtype.val_injective⟩
  let p := Spec.algebraMap k B
  have : LocallyOfFiniteType p := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  exact affine_firstResidue_of_regularAlteration k ℓ hi j (g ≫ p)
    (hasRegularAlteration_of_smooth k p g (hasRegularAlteration_of_powerSubalgebra k B powers reg))

section Surface

/-- The finite normalization of any integral variety of dimension at most two
has finitely many singular points, and all their completions are normal.
These are the three inputs to Lipman’s criterion (Stacks, Tag 0BGP). -/
theorem surfaceNormalization_lipmanInput {k : Type} [Field k] {Y : Scheme.{0}}
    [IsIntegral Y] [IsNoetherian Y] (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (hd : topologicalKrullDim Y ≤ 2) :
    ∃ hY : ∀ U : Y.Opens, IsCompact (U : Set Y) → (irreducibleComponents U).Finite,
      IsFinite (Scheme.normalization Y hY) ∧ (singularLocus (Y.normalizationScheme hY)).Finite ∧
      ∀ y : Y.normalizationScheme hY, y ∈ singularLocus (Y.normalizationScheme hY) →
        IsNormalRing (AdicCompletion (maximalIdeal ((Y.normalizationScheme hY).presheaf.stalk y))
          ((Y.normalizationScheme hY).presheaf.stalk y)) := by
  let hY := finite_irreducibleComponents_of_isCompact Y
  let N := Y.normalizationScheme hY
  let ν := Y.normalization hY
  have : IsFinite ν := Scheme.isFinite_normalization (isNagataScheme_of_locallyOfFiniteType_over_field k p) hY
  have : IsNormal N := Scheme.isNormal_normalizationScheme Y hY
  have : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian ν
  have : CompactSpace N := QuasiCompact.compactSpace_of_compactSpace ν
  have : IsNoetherian N := ⟨⟩
  refine ⟨hY,‹IsFinite ν›,finite_singularLocus_of_isJ2 N
    ((topologicalKrullDim_le_of_isIntegralHom ν).trans hd)
    (Scheme.isJ2_of_locallyOfFiniteType_over_field k (ν ≫ p)),fun y _ ↦ ?_⟩
  have : IsDomain (N.presheaf.stalk y) := (inferInstance : IsNormal N).stalk_isDomain y
  have : IsIntegrallyClosed (N.presheaf.stalk y) := (inferInstance : IsNormal N).stalk_normal y
  exact isNormalRing_adicCompletion_of_isExcellent_of_isNormalRing _
    (isExcellent_stalk_of_locallyOfFiniteType ((isExcellent_of_standard_classes_and_finiteType.{0,0}).1 k)
      (ν ≫ p) y) (IsNormalRing.of_isIntegrallyClosed _)

/-- Lipman supplies a regular alteration in dimension two over any field.
In dimensions zero and one, finite normalization is already regular. -/
theorem hasRegularAlteration_of_dimension_le_two {k : Type} [Field k] {Y : Scheme.{0}}
    [IsIntegral Y] [IsNoetherian Y] (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (hd : topologicalKrullDim Y ≤ 2) : HasRegularAlteration Y := by
  obtain ⟨hY,fin,sing,comp⟩ := surfaceNormalization_lipmanInput p hd
  refine ⟨inferInstance,?_⟩
  rcases eq_or_lt_of_le hd with h2|h1
  · refine ((tfae_exists_isAlteration_isRegular Y h2).out 4 1 rfl rfl).mp ?_
    exact ⟨hY,fin,sing,comp⟩
  let N := Y.normalizationScheme hY
  let ν := Y.normalization hY
  have : IsFinite ν := fin
  have : IsNormal N := Scheme.isNormal_normalizationScheme Y hY
  have : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian ν
  have : CompactSpace N := QuasiCompact.compactSpace_of_compactSpace ν
  have : IsNoetherian N := ⟨⟩
  have dim : topologicalKrullDim Y ≤ 1 := by
    have lt : topologicalKrullDim Y < ((1 : ℕ) : WithBot ℕ∞) + 1 := by simpa [one_add_one_eq_two] using h1
    exact_mod_cast ENat.WithBot.lt_add_one_iff.mp lt
  have reg := isRegular_of_isNormal_of_topologicalKrullDim_le_one N
    ((topologicalKrullDim_le_of_isIntegralHom ν).trans dim)
  have res : IsResolution ν := ⟨⟨Y.isBirational_normalization hY,inferInstance,inferInstance⟩,reg⟩
  exact ⟨N,ν,isAlteration_of_isResolution res,reg⟩

/-- Constructibility of the actual first ordinary direct image on a normal
affine chart smooth over an integral variety of dimension at most two. -/
theorem affine_firstResidue_of_smooth_over_surface {k : Type} [Field k] [IsAlgClosed k]
    {S X Y : Scheme.{0}} [IsAffine X] [IsNormal X] [IsIntegral X] [Nonempty S]
    [IsIntegral Y] [IsNoetherian Y] (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (dim : topologicalKrullDim Y ≤ 2) (g : X ⟶ Y) [Smooth g] (j : S ⟶ X) [IsOpenImmersion j]
    (ℓ : ℕ) [Fact ℓ.Prime] (hi : IsUnit (ℓ : k)) :
    IsConstructibleEtaleModule (ZMod ℓ)
      (((etaleModuleDirectImage.{0,0} (ZMod ℓ) j).rightDerived 1).obj
        (unitSheaf (X := S) ℓ)) := by
  exact affine_firstResidue_of_regularAlteration k ℓ hi j (g ≫ p)
    (hasRegularAlteration_of_smooth k p g (hasRegularAlteration_of_dimension_le_two p dim))

/-- A smooth surface chart supplies the alteration neighbourhood at a singular
point in the original three-space truncation criterion. -/
theorem hasLocalRegularAlteration_of_surfaceChart {k : Type} [Field k] [PerfectField k]
    {X T Y : Scheme.{0}} [IsIntegral X] [IsAffine T] [IsIntegral Y] [IsNoetherian Y]
    (u : T ⟶ X) [IsOpenImmersion u] {x : X} (onChart : x ∈ Set.range u.base)
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] (dim : topologicalKrullDim Y ≤ 2)
    (g : T ⟶ Y) [Smooth g] : HasLocalRegularAlteration X x := by
  have : Nonempty T := onChart.elim fun t _ ↦ ⟨t⟩
  have : IsIntegral T := isIntegral_of_isOpenImmersion u
  exact ⟨T,u,inferInstance,inferInstance,onChart,hasRegularAlteration_of_smooth k p g
    (hasRegularAlteration_of_dimension_le_two p dim)⟩

end Surface
end DimensionGrowth.Fourier
