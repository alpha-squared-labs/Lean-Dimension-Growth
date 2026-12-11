/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityDecidedCutComparison
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructibleDenseInterior
import TauCeti.Topology.KrullDimension.Irreducible

/-! On an irreducible scheme finite test trees of equal support agree
generically. Their compact towers therefore agree in top degree. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
namespace DimensionGrowth.EndpointOrthogonality
open Deligne EtaleCompactSections EtaleLinearHom
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem finiteTests_open {X : Scheme.{0}} [IrreducibleSpace X] (s : Finset X.Opens) :
    ∃ W : X.Opens, (W : Set X).Nonempty ∧ ∀ O ∈ s, W ≤ O ∨ O = ⊥ := by
  classical
  have : Nonempty X := IrreducibleSpace.toNonempty
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤,Set.univ_nonempty,fun O h ↦ (Finset.notMem_empty O h).elim⟩
  | insert O s _ ih =>
    obtain ⟨W,hw,rule⟩ := ih
    by_cases live : (O : Set X).Nonempty
    · have dense := (preirreducibleSpace_iff_open_dense X).mp inferInstance O.isOpen live
      obtain ⟨x,hW,hO⟩ := dense_iff_inter_open.mp dense W W.isOpen hw
      refine ⟨W ⊓ O,⟨x,hW,hO⟩,?_⟩
      intro V hv
      rcases Finset.mem_insert.mp hv with rfl | h
      · exact .inl inf_le_right
      · exact (rule V h).imp (inf_le_left.trans ·) id
    · have empty : O = ⊥ := SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp live)
      refine ⟨W,hw,fun V h ↦ ?_⟩
      rcases Finset.mem_insert.mp h with rfl | h
      · exact .inr empty
      · exact rule V h

/-- The common comparison open and its closed boundary are constructed
from the finite tests. If the ambient dimension is at most d+1 then the
boundary's dimension is at most d. -/
theorem irreducibleCut_commonOpen {V : Scheme.{0}} [IrreducibleSpace V] (A B : OpenClosedCut V)
    (same : A.support = B.support) (d : ℕ) (dim : topologicalKrullDim V ≤ (d+1 : ℕ)) :
    ∃ (W : V.Opens) (I : V.IdealSheafData), Set.range I.subschemeι = (Set.range W.ι)ᶜ ∧
      topologicalKrullDim I.subscheme ≤ d ∧ ∀ (R : Type) [CommRing R],
      Nonempty ((A.pull W.ι).selector R ≅ (B.pull W.ι).selector R) := by
  obtain ⟨W,⟨x,hx⟩,tests⟩ := finiteTests_open (A.opens ∪ B.opens)
  have : Nonempty W.toScheme := ⟨⟨x,hx⟩⟩
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨(W : Set V)ᶜ,W.isOpen.isClosed_compl⟩ : Closeds V)
  have out : Set.range I.subschemeι = (Set.range W.ι)ᶜ := by
    rw [Scheme.Opens.range_ι,Scheme.IdealSheafData.range_subschemeι,Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  refine ⟨W,I,out,?_,?_⟩
  · have miss (C : Set V) (mem : C ∈ irreducibleComponents V) : ¬ C ⊆ closure (Set.range I.subschemeι) := by
      rw [irreducibleComponents_eq_singleton,Set.mem_singleton_iff] at mem
      rw [mem,I.subschemeι.isClosedEmbedding.isClosed_range.closure_eq,out,Scheme.Opens.range_ι]
      exact fun h ↦ (h (Set.mem_univ x)) hx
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
  · intro R _
    apply selectorIso_of_decidedCuts
    · simp only [OpenClosedCut.support_pull,same]
    · intro O ho
      rw [OpenClosedCut.opens_pull,OpenClosedCut.opens_pull,←Finset.image_union] at ho
      obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp ho
      rcases tests U hU with yes | no
      · exact .inl (top_unique (fun y _ ↦ yes y.property))
      · subst U
        exact .inr (by ext y; rfl)

end DimensionGrowth.EndpointOrthogonality
