/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilFieldFixedSection
import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilGroundChange
import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoCriteria
import StacksFrontier.AlgebraicGeometry.AmplePullbackCovering.Basic
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Factorization

/-! Katz, Estimates for “Singular” Exponential Sums, Lemma 12, p. 885.
Singular loci of intrinsic members and of field-valued fibres in the original total space. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.Ample Stacks.TensorPowers Stacks.GradedSections Stacks.SectionProduct
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- Over a field the singular locus of every locally finite type scheme is closed (Stacks 07R4). -/
theorem isClosed_singularLocus_over_field {k : Type} [Field k] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] : IsClosed (singularLocus Y) := by
  have fieldJ2 : _root_.IsJ2 k := by
    apply ((_root_.isJ2_tfae k).out 3 1).mp
    intro S _ _ _
    have : IsArtinianRing S := IsArtinianRing.of_finite k S
    exact isOpen_discrete _
  exact (((Scheme.isJ2_Spec_iff k).mpr fieldJ2).isOpen_regularLocus f).isClosed_compl

private theorem dimension_of_fixed_hyperplane {k : Type} [Field k] {X V : Scheme.{0}} [IsNoetherian X]
    (f : X ⟶ Spec (.of k)) [IsProper f] (he : Equidimensional X)
    (I : X.IdealSheafData) (hp : Stacks.Divisors.IsLocallyPrincipal I)
    (M : X.Modules) [IsInvertibleModule X M] (amp : IsAmple X M) (L : Γ(M, ⊤))
    (e : ((intrinsicSectionIdeal M L).comap I.subschemeι).subscheme ≅ V)
    (codim : topologicalKrullDim V + 2 ≤ topologicalKrullDim X) :
    topologicalKrullDim (singularLocus I.subscheme) ≤ max 0 (topologicalKrullDim (singularLocus V) + 1) := by
  let i := I.subschemeι
  let B := (Scheme.Modules.pullback i).obj M
  let s := pullbackGlobalSections i M L
  have hM : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M := ‹IsInvertibleModule X M›
  have ample : IsAmple I.subscheme B :=
    Stacks.AmplePullbackCovering.isAmple_modulePullback_of_immersion_or_isEmbedding i M amp
      (Or.inl ⟨inferInstance, inferInstance⟩)
  have eq : intrinsicSectionIdeal B s = (intrinsicSectionIdeal M L).comap i :=
    Stacks.Divisors.zeroScheme_pullback i M L
  let v := eqToIso (congrArg Scheme.IdealSheafData.subscheme eq) ≪≫ e
  have hdim := (Scheme.homeoOfIso v).isHomeomorph.topologicalKrullDim_eq
  have dim : topologicalKrullDim (intrinsicSectionIdeal B s).subscheme + 2 ≤ topologicalKrullDim X := by rwa [hdim]
  exact (singularLocus_dimension_of_nested_section f he I hp B ample s (isClosed_singularLocus_over_field (i ≫ f)) dim).trans
    (max_le_max_left _ (add_le_add_left (singularLocus_dim_le_of_iso v) 1))

variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
  (A : X.Modules) [IsInvertibleModule X A] (m : ℕ) (L : powSections A 1) (G : powSections A m)
  (H : Γ(natTensorPow A (1 + m), ⊤)) (t : Γ(X, ⊤))
local notation "J" => intrinsicSectionIdeal (natTensorPow A 1) (globalSection X _ L)
local notation "I" => intrinsicSectionIdeal (natTensorPow A (1+m)) ((intrinsicPencilMember A m L G H t).eval (op ⊤))
local notation "I₀" => intrinsicSectionIdeal (natTensorPow A (1+m)) H

private theorem linearPower_ample (amp : IsAmple X A) : IsAmple X (natTensorPow A 1) := by
  let e : natTensorPow A 1 ≅ A := eqToIso (Stacks.SectionRingGeometric.natTensorPow_eq_tensorPow
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) A 1) ≪≫ tensorPowModuleOneIso X A
  exact (Stacks.RelativeVeryAmple.isAmple_congr _ _ e).mpr amp

include f in
/-- The singular-locus dimension bound on an intrinsic member H − tLG, for any global scalar t. -/
theorem intrinsicMember_singularLocus_dimension [IsProper f] (he : Equidimensional X) (amp : IsAmple X A)
    (codim : topologicalKrullDim ((I₀).comap (J).subschemeι).subscheme + 2 ≤ topologicalKrullDim X) :
    topologicalKrullDim (singularLocus (I).subscheme) ≤
      max 0 (topologicalKrullDim (singularLocus ((I₀).comap (J).subschemeι).subscheme) + 1) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  exact dimension_of_fixed_hyperplane f he (I)
    (@isLocallyPrincipal_zeroScheme X _ (isInvertibleModule_natTensorPow A _) _)
    _ (linearPower_ample A amp) _ (intrinsicMember_fixedSectionIso A m L G H t) codim

variable {K : Type} [Field K] [Algebra k K] (u : K)
local notation "eK" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "a" => pullback.fst f (eK)
local notation "b" => pullback.snd f (eK)
local notation "Y" => (pullback f (eK) : Scheme)
local notation "Jk" => (J).comap (a)
local notation "Ik" => intrinsicSectionIdeal (natTensorPow ((Scheme.Modules.pullback (a)).obj A) (1+m))
  ((pencilFieldMember f A m L G H u).eval (op ⊤))
local notation "Z" => (((I₀).comap (a)).comap (Jk).subschemeι).subscheme

/-- The singular locus of the fibre of the original family over any field-valued parameter
is bounded by that of the fixed hyperplane section over the same field. -/
theorem pencilFibre_singularLocus_dimension [IsProper f] (he : Equidimensional (Y)) (amp : IsAmple X A)
    (codim : topologicalKrullDim (Z) + 2 ≤ topologicalKrullDim (Y)) :
    topologicalKrullDim (singularLocus (pullback (intrinsicTotalProjection f A m L G H) (pencilFieldParameter (k := k) u))) ≤
      max 0 (topologicalKrullDim (singularLocus (Z)) + 1) := by
  have : IsProper (b) := inferInstanceAs (IsProper (pullback.snd f (eK)))
  have := LocallyOfFiniteType.isLocallyNoetherian (b)
  have : CompactSpace (Y) := QuasiCompact.compactSpace_of_compactSpace (b)
  have : IsNoetherian (Y) := {}
  have : IsAffineHom (a) := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom (eK))
  let M := natTensorPow A 1
  let B := (Scheme.Modules.pullback (a)).obj M
  let s := pullbackGlobalSections (a) M (globalSection X M L)
  have hM : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M := isInvertibleModule_natTensorPow A 1
  have eq : intrinsicSectionIdeal B s = (Jk) := Stacks.Divisors.zeroScheme_pullback (a) M _
  let v := eqToIso (congrArg (fun J' : (Y).IdealSheafData => (J'.comap (Ik).subschemeι).subscheme) eq) ≪≫
    pencilFieldMember_fixedSectionIso f A m L G H u
  obtain ⟨i, sq, _⟩ := pencilFieldMember_cartesian f A m L G H u
  exact (singularLocus_dim_le_of_iso sq.isoPullback.symm).trans
    (dimension_of_fixed_hyperplane (b) he (Ik)
      (@isLocallyPrincipal_zeroScheme _ _ (isInvertibleModule_natTensorPow _ _) _)
      B (sectionPolarization_ample (a) M (linearPower_ample A amp)) s v codim)

private theorem doubleSection_dimension {W : Scheme.{0}} (first second : W.IdealSheafData) :
    topologicalKrullDim (second.comap first.subschemeι).subscheme =
      topologicalKrullDim ((first.support : Set W) ∩ second.support : Set W) := by
  let v := (second.comap first.subschemeι).subschemeι ≫ first.subschemeι
  have him : Set.range v = (first.support : Set W) ∩ second.support := by
    change Set.range (first.subschemeι ∘ (second.comap first.subschemeι).subschemeι) = _
    rw [Set.range_comp, Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap,
      Closeds.coe_preimage, Set.image_preimage_eq_range_inter, Scheme.IdealSheafData.range_subschemeι]
  exact v.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.trans
    (congrArg (fun T : Set W ↦ topologicalKrullDim T) him)

private theorem doubleSection_dimension_baseChange {W V : Scheme.{0}} (g : V ⟶ W)
    [IsIntegralHom g] [Surjective g] (first second : W.IdealSheafData) :
    topologicalKrullDim ((second.comap g).comap (first.comap g).subschemeι).subscheme =
      topologicalKrullDim (second.comap first.subschemeι).subscheme := by
  rw [doubleSection_dimension, doubleSection_dimension, Scheme.IdealSheafData.support_comap,
    Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, Closeds.coe_preimage, ← Set.preimage_inter]
  exact dim_preimage_closed_of_integral_surjective g _ (first.support.isClosed.inter second.support.isClosed)

local notation "Ω" => AlgebraicClosure k
local notation "eΩ" => Spec.map (CommRingCat.ofHom (algebraMap k (Ω)))
local notation "aΩ" => pullback.fst f (eΩ)
local notation "YΩ" => (pullback f (eΩ) : Scheme)
local notation "ZΩ" => (((I₀).comap (aΩ)).comap ((J).comap (aΩ)).subschemeι).subscheme

/-- Katz, Lemma 12, on all geometric parameters of the original pencil. The codimension
and equidimensional branch are tested over k. In the integral branch geometric integrality suffices. -/
theorem geometricPencilFibre_singularLocus_dimension [IsProper f] (amp : IsAmple X A)
    (geom : IsIntegral (YΩ) ∨ (∀ C ∈ irreducibleComponents X, topologicalKrullDim C = topologicalKrullDim X))
    (base : topologicalKrullDim ((I₀).comap (J).subschemeι).subscheme + 2 ≤ topologicalKrullDim X) (z : Ω) :
    topologicalKrullDim (singularLocus (pullback (intrinsicTotalProjection f A m L G H) (pencilFieldParameter (k := k) z))) ≤
      max 0 (topologicalKrullDim (singularLocus (ZΩ)) + 1) := by
  have : IsIntegralHom (eΩ) := IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  obtain ⟨hf, hs⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap k (Ω)))).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have : Flat (aΩ) := MorphismProperty.pullback_fst _ _ hf
  have : Surjective (aΩ) := MorphismProperty.pullback_fst _ _ hs
  have : IsIntegralHom (aΩ) := inferInstanceAs (IsIntegralHom (pullback.fst f (eΩ)))
  have he : Equidimensional (YΩ) := by
    rcases geom with hi | eqd
    · exact Equidimensional.of_preirreducibleSpace _
    · intro C hC V hV
      exact (component_dim_of_flat_integral_surjective (aΩ) eqd C hC).trans
        (component_dim_of_flat_integral_surjective (aΩ) eqd V hV).symm
  apply pencilFibre_singularLocus_dimension f A m L G H z he amp
  rwa [doubleSection_dimension_baseChange, topologicalKrullDim_eq_of_isIntegralHom_of_surjective (aΩ)]

end DimensionGrowth.Katz
