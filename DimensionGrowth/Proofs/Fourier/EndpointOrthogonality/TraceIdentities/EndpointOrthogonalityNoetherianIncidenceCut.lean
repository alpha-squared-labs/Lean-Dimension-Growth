/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityClopenTestRegions
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityDisjointCutGluing
import TauCeti.Topology.KrullDimension.Irreducible
import TauCeti.Topology.Irreducible

/-! Finite cut trees of equal support agree on a dense open of every
Noetherian scheme, including reducible schemes. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
namespace DimensionGrowth.EndpointOrthogonality
open Deligne EtaleCompactSections EtaleLinearHom
open scoped Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}}

private theorem clopenCuts_agree (A B : OpenClosedCut X) (same : A.support = B.support)
    (closed : ∀ O ∈ A.opens ∪ B.opens, IsClosed (O : Set X)) (R : Type) [CommRing R] :
    Nonempty (A.selector R ≅ B.selector R) := by
  obtain ⟨I,inst,U,non,cover,disj,tests⟩ := clopenTests_partition _ closed
  refine ⟨disjointCut_glue U cover disj (fun i ↦ ?_)⟩
  have : Nonempty (U i).toScheme := by obtain ⟨x,hx⟩ := non i; exact ⟨⟨x,hx⟩⟩
  refine A.selectorBaseChange (U i).ι R ≪≫ Functor.isoWhiskerLeft _ ?_ ≪≫ (B.selectorBaseChange (U i).ι R).symm
  apply Classical.choice
  apply selectorIso_of_decidedCuts
  · simp only [OpenClosedCut.support_pull,same]
  · intro V hV
    rw [OpenClosedCut.opens_pull,OpenClosedCut.opens_pull,←Finset.image_union] at hV
    obtain ⟨O,hO,rfl⟩ := Finset.mem_image.mp hV
    rcases tests i O hO with yes | no
    · exact .inl (top_unique (fun y _ ↦ yes y.property))
    · refine .inr (bot_unique (fun y hy ↦ ?_))
      exact (Set.disjoint_left.mp (Opens.coe_disjoint.mpr no)) y.property hy

/-- Any two finite trees of equal support give naturally isomorphic
selectors on a dense open. All finite precision maps are covered. -/
theorem finiteCuts_denseAgreement (A B : OpenClosedCut X) (same : A.support = B.support) :
    ∃ W : X.Opens, Dense (W : Set X) ∧ ∀ (R : Type) [CommRing R],
      Nonempty ((A.pull W.ι).selector R ≅ (B.pull W.ι).selector R) := by
  obtain ⟨W,dense,closed⟩ := finiteCuts_denseClopenOpen (A.opens ∪ B.opens)
  refine ⟨W,dense,fun R _ ↦ clopenCuts_agree _ _ (by simp only [OpenClosedCut.support_pull,same]) ?_ R⟩
  intro O hO
  rw [OpenClosedCut.opens_pull,OpenClosedCut.opens_pull,←Finset.image_union] at hO
  obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hO
  exact closed V hV

/-- Removing the common discrepancy loses at least one dimension on
every irreducible component of the Noetherian support. -/
theorem noetherianCut_commonOpen [NoetherianSpace X] (A B : OpenClosedCut X)
    (same : A.support = B.support) (d : ℕ) (dim : topologicalKrullDim X ≤ (d+1 : ℕ)) :
    ∃ (W : X.Opens) (I : X.IdealSheafData), Set.range I.subschemeι = (Set.range W.ι)ᶜ ∧
      topologicalKrullDim I.subscheme ≤ d ∧ ∀ (R : Type) [CommRing R],
      Nonempty ((A.pull W.ι).selector R ≅ (B.pull W.ι).selector R) := by
  obtain ⟨W,dense,agree⟩ := finiteCuts_denseAgreement A B same
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨(W : Set X)ᶜ,W.isOpen.isClosed_compl⟩ : Closeds X)
  have out : Set.range I.subschemeι = (Set.range W.ι)ᶜ := by
    rw [Scheme.Opens.range_ι,Scheme.IdealSheafData.range_subschemeι,Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  refine ⟨W,I,out,?_,agree⟩
  have miss (C : Set X) (mem : C ∈ irreducibleComponents X) : ¬ C ⊆ closure (Set.range I.subschemeι) := by
    obtain ⟨x,hx,hit⟩ := dense_iff_inter_open.mp dense (interior C) isOpen_interior
      (NoetherianSpace.finite_irreducibleComponents.nonempty_interior_of_mem_irreducibleComponents mem)
    rw [I.subschemeι.isClosedEmbedding.isClosed_range.closure_eq,out,Scheme.Opens.range_ι]
    exact fun incl ↦ incl (interior_subset hx) hit
  have upper := (I.subschemeι.isClosedEmbedding.isInducing.topologicalKrullDim_add_one_le_of_forall_not_subset miss).trans dim
  cases h : topologicalKrullDim I.subscheme with
  | bot => exact bot_le
  | coe a =>
    rw [h] at upper
    cases a with
    | top => exact False.elim ((ENat.natCast_lt_top (d+1)).not_ge (by exact_mod_cast upper))
    | coe a =>
      have le : a+1 ≤ d+1 := by exact_mod_cast upper
      exact_mod_cast Nat.le_of_succ_le_succ le

end DimensionGrowth.EndpointOrthogonality
