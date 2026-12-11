/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightIrreducibleCoefficientBlocks
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! A finite quotient of the arithmetic fundamental group detects the
invariant subspaces of a given continuous coefficient representation.
The matrix-image span is preserved by any subgroup surjecting onto it. -/
public noncomputable section
open Filter Matrix Stacks.EtaleCohomology
open scoped Topology
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [TotallyDisconnectedSpace Γ]

/-- For a continuous map from a profinite group to a finite dimensional
normed vector space, any set meeting every coset of some open normal
subgroup has the same linear span of values as the entire group. -/
theorem exists_finiteQuotient_preserving_span {D V : Type*} [NontriviallyNormedField D] [CompleteSpace D]
    [NormedAddCommGroup V] [NormedSpace D V] [FiniteDimensional D V] (f : Γ → V) (ct : Continuous f) :
    ∃ N : OpenNormalSubgroup Γ, ∀ S : Set Γ,
      (∀ u : Γ ⧸ N.toSubgroup, ∃ s ∈ S, (s : Γ ⧸ N.toSubgroup) = u) →
      Submodule.span D (f '' S) = Submodule.span D (Set.range f) := by
  classical
  obtain ⟨J,a,_,sp,ind⟩ := exists_linearIndependent' D f
  have : Finite J := ind.finite
  let : Fintype J := Fintype.ofFinite J
  let translate := fun (u : J → Γ) (j : J) ↦ f (u j * a j)
  have cont : Continuous translate := continuous_pi fun j ↦ ct.comp ((continuous_apply j).mul continuous_const)
  have mem : {u | LinearIndependent D (translate u)} ∈ 𝓝 (1 : J → Γ) := by
    apply (isOpen_setOfPred_linearIndependent.preimage cont).mem_nhds
    change LinearIndependent D (fun j ↦ f (1 * a j))
    simpa only [one_mul,Function.comp_def] using ind
  rw [nhds_pi,Filter.mem_pi] at mem
  obtain ⟨I,_,U,nh,sub⟩ := mem
  obtain ⟨O,hO,openO,one⟩ := mem_nhds_iff.mp (Filter.iInter_mem.mpr nh)
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one openO one
  refine ⟨N,fun S all ↦ ?_⟩
  choose s hs eq using fun j ↦ all (a j : Γ ⧸ N.toSubgroup)
  have pert : (fun j ↦ s j / a j) ∈ I.pi U := fun j _ ↦
    Set.mem_iInter.mp (hO (hN (QuotientGroup.eq_iff_div_mem.mp (eq j)))) j
  have ind' : LinearIndependent D (f ∘ s) := by
    have h : LinearIndependent D (fun j ↦ f (s j / a j * a j)) := sub pert
    simpa only [div_mul_cancel,Function.comp_def] using h
  have small : Submodule.span D (Set.range (f ∘ s)) ≤ Submodule.span D (f '' S) :=
    Submodule.span_mono (by rintro _ ⟨j,rfl⟩; exact ⟨_,hs j,rfl⟩)
  have large := Submodule.span_mono (R:=D) (Set.image_subset_range f S)
  apply Submodule.eq_of_le_of_finrank_le large
  rw [←sp,finrank_span_eq_card ind,←finrank_span_eq_card ind']
  exact Submodule.finrank_mono small

/-- A curve whose arithmetic group hits every element of this finite
quotient preserves absolute irreducibility after extending scalars to
the specified complete normed coefficient field. -/
theorem exists_finiteQuotient_preserving_irreducibility {E D : Type*} [Field E]
    [NontriviallyNormedField D] [CompleteSpace D] [Algebra E D] {r : ℕ}
    (ρ : Γ →* GL (Fin r) E)
    (ct : Continuous fun g ↦ (ρ g).val.map (algebraMap E D))
    (irr : IsIrreducibleAfterScalarExtension D ρ) :
    ∃ N : OpenNormalSubgroup Γ, ∀ {H : Type*} [Group H] (φ : H →* Γ),
      Function.Surjective ((QuotientGroup.mk' N.toSubgroup).comp φ) →
      IsIrreducibleAfterScalarExtension D (ρ.comp φ) := by
  classical
  let M := fun g ↦ (ρ g).val.map (algebraMap E D)
  obtain ⟨N,test⟩ := exists_finiteQuotient_preserving_span (D:=D) (V:=Fin r → Fin r → D) M ct
  refine ⟨N,fun φ onto W hW ↦ irr W (fun g v hv ↦ ?_)⟩
  have eq := test (Set.range φ) (fun q ↦ by obtain ⟨h,he⟩ := onto q; exact ⟨_,⟨h,rfl⟩,he⟩)
  let P : Submodule D (Matrix (Fin r) (Fin r) D) :=
    { carrier := {A | ∀ w ∈ W, A *ᵥ w ∈ W}
      zero_mem' := fun w _ ↦ by simp only [Matrix.zero_mulVec]; exact W.zero_mem
      add_mem' := fun {A B} hA hB w hw ↦ by rw [Matrix.add_mulVec]; exact W.add_mem (hA w hw) (hB w hw)
      smul_mem' := fun c A hA w hw ↦ by rw [Matrix.smul_mulVec]; exact W.smul_mem c (hA w hw) }
  have le : Submodule.span D (M '' Set.range φ) ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨h,rfl⟩,rfl⟩
    exact hW h
  rw [eq] at le
  exact le (Submodule.subset_span (Set.mem_range_self g)) v hv

end DimensionGrowth
