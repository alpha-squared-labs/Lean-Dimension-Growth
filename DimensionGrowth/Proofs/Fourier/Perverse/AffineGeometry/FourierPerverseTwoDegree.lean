/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseWindowSupport
public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerversePointComparison
import StacksFrontier.Topology.Sober.Generization
import StacksFrontier.Topology.Spectral.BijectionHomeomorph
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.SpecializationTrdeg
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowTruncation
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! Noetherian induction on the bottom support of an ordinary two-degree complex. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable (k : Type) [Field k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "A₀" => EtaleModules.{0,0} Λ (V)
local notation "P" => vectorBoundedConstructible k m Λ
local notation "U" => vectorUpperCondition k m Λ 0
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i
local notation "G" s:arg => etaleModuleForgetAb.{0,0} Λ (V) ⋙ smallEtaleStalkAb (GeometricPoint.hom s)


local notation "bottomSupport" K:arg => smallEtaleSupport ((etaleModuleForgetAb.{0,0} Λ (V)).obj ((H (-1:ℤ)).obj (ObjectProperty.FullSubcategory.obj K)))


/-- Every complex in ordinary degrees [−1,0] on affine space has its
middle-perverse truncation, with arbitrary constructible cohomology
and arbitrary extension class, in every dimension. -/
theorem vectorPerverseTruncation_twoDegrees (K : (P).FullSubcategory)
    (ge : K.obj.IsGE (-1)) (le : K.obj.IsLE 0) :
    (U).extensionProduct (U).rightOrthogonal K := by
  classical
  let π := fourierVectorBase k m
  have : LocallyOfFiniteType π := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : SpectralSpace (V) := Scheme.spectralSpace_of_compactSpace_quasiSeparatedSpace _
  have aux (Z : TopologicalSpace.Closeds (V)) : ∀ D : (P).FullSubcategory, D.obj.IsGE (-1) → D.obj.IsLE 0 →
      (bottomSupport D) ⊆ (Z : Set (V)) → (U).extensionProduct (U).rightOrthogonal D := by
    apply (wellFounded_lt (α := TopologicalSpace.Closeds (V))).induction Z
    clear Z
    intro Z ih D geD leD incl
    by_cases high : ∃ q ∈ (bottomSupport D), 2 ≤ residueTrdeg k π q
    · obtain ⟨q,hq,qd⟩ := high
      have : QuasiSober (Z : Set (V)) := Z.isClosed.isClosedEmbedding_subtypeVal.quasiSober
      let q' : (Z : Set (V)) := ⟨q,incl hq⟩
      let comp : irreducibleComponents (Z : Set (V)) :=
        ⟨irreducibleComponent q',irreducibleComponent_mem_irreducibleComponents q'⟩
      let eta := genericPoints.ofComponent comp
      let x : (V) := eta.val.val
      have xq : x ⤳ q := (subtype_specializes_iff _ _).mp
        ((genericPoints.isGenericPoint_ofComponent comp).specializes (show q' ∈ comp.val from mem_irreducibleComponent))
      have dim : 2 ≤ residueTrdeg k π x := by
        by_cases eq : x=q
        · rwa [eq]
        · exact qd.trans (trdeg_residueField_lt_of_specialization k (V) π xq eq).le
      obtain ⟨Y,f,geY,hc,ro,hm⟩ := vectorWindow_pointComparison k m Λ D geD leD x dim
      obtain ⟨L,R,i,p,b,hd,geL,leL,hr,sub,hx⟩ := vectorWindow_removePoint k m Λ D geD x Y f geY hc ro hm
      let Z' := TopologicalSpace.Closeds.closure (bottomSupport L)
      have sub' : (bottomSupport L) ⊆ (Z : Set (V)) := sub.trans incl
      have lt : Z' < Z := lt_of_le_not_ge (TopologicalSpace.Closeds.closure_le.mpr sub') (by
        intro h
        have mem : x ∈ closure (bottomSupport L) := h eta.val.property
        obtain ⟨y,hy,sp⟩ := (constructibleModule_smallSupport Λ _ (L.property.2 (-1))).exists_mem_specializes_of_mem_closure mem
        have eq : (⟨y,sub' hy⟩ : (Z : Set (V))) = eta.val :=
          TopologicalSpace.forall_specializes_eq_of_mem_genericPoints eta.property _
            ((subtype_specializes_iff _ _).mpr sp)
        have eqx : y = x := congrArg Subtype.val eq
        exact hx (eqx ▸ hy))
      have good := ih Z' lt L geL leL subset_closure
      have glue : ((U).extensionProduct (U).rightOrthogonal).extensionProduct (U).rightOrthogonal D :=
        ⟨L,R,i,p,b,hd,good,hr⟩
      rw [ObjectProperty.extensionProduct_assoc] at glue
      exact ObjectProperty.monotone_extensionProduct_right (U)
        (ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl) D glue
    · apply vectorPerverseTruncation_of_lowerSupport k m Λ D leD
      intro i hi s n hn gt
      by_cases low : i < -1
      · exact (G s).map_isZero (DerivedCategory.Plus.isZero_homology_of_isGE D.obj (-1) i low)
      · obtain rfl : i = -1 := by omega
        by_contra live
        apply high
        refine ⟨_,⟨s,rfl,live⟩,?_⟩
        exact (show (2 : Cardinal) ≤ n by exact_mod_cast (show 2 ≤ n by omega)).trans hn
  exact aux (TopologicalSpace.Closeds.closure (bottomSupport K)) K ge le subset_closure

end DimensionGrowth.Fourier
