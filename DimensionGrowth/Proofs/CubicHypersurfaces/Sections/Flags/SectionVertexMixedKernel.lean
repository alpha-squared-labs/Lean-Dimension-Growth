/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.SectionHessianRankGain
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinarySectionRadical
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRanks
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! For an injective pairing from the section vertex into the hyperplane dual,
the orthogonal complement inside the hyperplane has the expected dimension.
A one-dimensional radical on the hyperplane is in the full kernel whenever
the ambient symmetric matrix fails to have full rank. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {n : ℕ}

theorem sectionMixedOrthogonal_exists (M : Mat k n) (sym : M.IsSymm)
    (E H : Submodule k (Vec k n))
    (separates : ∀ e∈E,(∀ h∈H,h ⬝ᵥ M *ᵥ e=0) → e=0) :
    ∃ W : Submodule k (Vec k n),finrank k W+finrank k E=finrank k H ∧
      ∀ w,w∈W ↔ w∈H ∧ ∀ e∈E,e ⬝ᵥ M *ᵥ w=0 := by
  let B := (Matrix.toBilin' M).compl₁₂ E.subtype H.subtype
  have pair (e : E) (h : H) : B e h=e.val ⬝ᵥ M *ᵥ h.val := Matrix.toBilin'_apply' M e.val h.val
  have inj : Function.Injective B := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro e he
    refine Subtype.ext (separates e.val e.property ?_)
    intro h hh
    exact sym.dotProduct_mulVec_comm.trans ((pair e ⟨h,hh⟩).symm.trans (DFunLike.congr_fun he ⟨h,hh⟩))))
  have full := LinearMap.range_eq_top.mpr (LinearMap.flip_surjective_iff₁.mpr inj)
  have size := B.flip.finrank_range_add_finrank_ker
  rw [full,finrank_top,Subspace.dual_finrank_eq] at size
  refine ⟨B.flip.ker.map H.subtype,by rw [Submodule.finrank_map_subtype_eq,add_comm,size],fun w ↦ ⟨?_,?_⟩⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v.property,fun e he ↦ (pair ⟨e,he⟩ v).symm.trans (DFunLike.congr_fun (show B.flip v=0 from hv) ⟨e,he⟩)⟩
  · rintro ⟨hw,van⟩
    exact ⟨⟨w,hw⟩,show B.flip ⟨w,hw⟩=0 from LinearMap.ext fun e ↦ (pair e _).trans (van e.val e.property),rfl⟩

theorem sectionMixedRadical_lifts (M : Mat k n) (sym : M.IsSymm) (H A W : Submodule k (Vec k n))
    (width : finrank k H+1=n) (size : finrank k A+1=finrank k W) (inside : A≤W)
    (inc : restrictedMatrixRadical M H≤W)
    (separates : ∀ a∈A,a∈restrictedMatrixRadical M H → a=0)
    (degenerate : restrictedMatrixRadical M H≠⊥) (low : M.rank<n) :
    ∃ d∈W,d∉A ∧ M *ᵥ d=0 ∧ ∀ w∈W,∃ a∈A,M *ᵥ (w+a)=0 := by
  let D := restrictedMatrixRadical M H
  obtain ⟨d,hd,nd⟩ := Submodule.exists_mem_ne_zero_of_ne_bot degenerate
  have out : d∉A := fun ha ↦ nd (separates d ha hd)
  have span : A ⊔ k ∙ d=W := Submodule.eq_of_le_of_finrank_le
    (sup_le inside ((Submodule.span_singleton_le_iff_mem ..).mpr (inc hd)))
    (by rw [Submodule.finrank_sup_span_singleton out,size])
  have dis : A ⊓ D=⊥ := le_antisymm (fun a ha ↦ separates a ha.1 ha.2) bot_le
  have total := A.finrank_sup_add_finrank_inf_eq D
  rw [dis,finrank_bot,add_zero] at total
  have upper := Submodule.finrank_mono (sup_le inside inc : A ⊔ D≤W)
  have pos := Submodule.one_le_finrank_iff.mpr degenerate
  have dim : finrank k D=1 := by change 1≤finrank k D at pos;omega
  have bound := restrictedMatrix_rank_lower M sym H
  change finrank k H-finrank k D+2*finrank k (D.map M.mulVecLin)≤M.rank at bound
  have hpos := Submodule.finrank_mono (inf_le_left : D≤H)
  have zero : D.map M.mulVecLin=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have member := Submodule.mem_map_of_mem (f:=M.mulVecLin) (show d∈D from hd)
  rw [zero] at member
  have kill : M *ᵥ d=0 := member
  refine ⟨d,inc hd,out,kill,?_⟩
  intro w hw
  obtain ⟨a,ha,z,hz,eq⟩ := Submodule.mem_sup.mp (span.symm ▸ hw)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  refine ⟨-a,A.neg_mem ha,?_⟩
  rw [←eq,show a+c • d+-a=c • d by abel,mulVec_smul,kill,smul_zero]

end DimensionGrowth
