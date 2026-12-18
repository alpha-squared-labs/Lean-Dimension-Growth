/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.NormalEscape
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m : ℕ} {ι : Type} {U : Ultrafilter ι}
  {A : ι → Submodule k (Vec k n)}

theorem mappedRank (q : Vec k n →ₗ[k] Vec k m) {S : Submodule k (Vec k n)}
    (dis : Disjoint S q.ker) : finrank k (S.map q) = finrank k S := by
  let f := q.comp S.subtype
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    exact Subtype.ext (Submodule.disjoint_def.mp dis x x.property hx)
  have eq : S.map q = f.range := by simp [f,LinearMap.range_comp]
  rw [eq]
  exact (LinearEquiv.ofInjective f inj).finrank_eq.symm

theorem lineDisjoint {h : Vec k n} {S : Submodule k (Vec k n)}
    (out : h ∉ S) : Disjoint S (k ∙ h) := by
  apply Submodule.disjoint_def.mpr
  intro a ha ma
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp ma
  by_cases nz : r = 0
  · simp [nz]
  exact (out (by simpa [smul_smul,nz] using S.smul_mem r⁻¹ ha)).elim

theorem twoSpan {h a : Vec k n} (ne : h ≠ 0) (outside : a ∉ k ∙ h) :
    finrank k ((k ∙ h) ⊔ (k ∙ a) : Submodule k _) = 2 := by
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (k ∙ h) (k ∙ a)
  have nz : a ≠ 0 := by rintro rfl; exact outside (Submodule.zero_mem _)
  rw [(lineDisjoint outside).eq_bot,finrank_bot,finrank_span_singleton ne,finrank_span_singleton nz] at dim
  simpa using dim

def regularChoice (U : Ultrafilter ι) (A : ι → Submodule k (Vec k n)) (P : Submodule k (Vec k n)) :=
  ∀ S : Submodule k (Vec k n), finrank k S = 2 → ¬ S ≤ P → ∀ᶠ i in U, Disjoint S (A i)

theorem moveQuotient {P : Submodule k (Vec k n)} {h : Vec k n} (move : Moving U A)
    (reg : regularChoice U A P) (out : h ∉ P)
    (q : Vec k n →ₗ[k] Vec k m) (sur : Function.Surjective q) (ker : q.ker = k ∙ h) :
    Moving U (fun i ↦ (A i).map q) := by
  have nz : h ≠ 0 := by rintro rfl; exact out P.zero_mem
  constructor
  · filter_upwards [move.two,move.avoids h nz] with i dim outside
    exact (mappedRank q (ker ▸ lineDisjoint outside)).trans dim
  · intro T ne
    have gap : T.comap q ≠ ⊤ := by
      intro eq
      apply ne
      apply top_unique
      intro x _
      obtain ⟨y,rfl⟩ := sur x
      exact (show y ∈ T.comap q by rw [eq]; exact Submodule.mem_top)
    filter_upwards [move.escapes _ gap] with i hi
    exact fun h ↦ hi (Submodule.map_le_iff_le_comap.mp h)
  · intro a na
    obtain ⟨v,rfl⟩ := sur a
    have nv : v ∉ k ∙ h := by rw [←ker];exact na
    let S := (k ∙ h) ⊔ (k ∙ v)
    have left : h ∈ S := (le_sup_left : k ∙ h ≤ S) (Submodule.mem_span_singleton_self _)
    have right : v ∈ S := (le_sup_right : k ∙ v ≤ S) (Submodule.mem_span_singleton_self _)
    filter_upwards [reg S (twoSpan nz nv) (fun le ↦ out (le left))] with i dis
    rintro ⟨u,hu,eq⟩
    have sub : u-v ∈ k ∙ h := by rw [←ker,LinearMap.mem_ker,map_sub,eq,sub_self]
    have mem : u ∈ S := by
      simpa using S.add_mem ((le_sup_left : k ∙ h ≤ S) sub) right
    rw [Submodule.disjoint_def.mp dis u mem hu,map_zero] at eq
    exact na eq.symm


end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest

def Claim.sharpNormalQuotient : Prop :=
  ∀ {k : Type} [Field k] {n : ℕ} {ι : Type} {U : Ultrafilter ι} {A : ι → Submodule k (Vec k n)},
    Moving U A → 5 ≤ n → ∃ P : Submodule k (Vec k n), finrank k P ≤ 2 ∧ regularChoice U A P ∧
      ∀ h ∉ P, ∀ {m : ℕ} (q : Vec k n →ₗ[k] Vec k m), Function.Surjective q →
        q.ker = k ∙ h → Moving U (fun i ↦ (A i).map q)

theorem Result.sharpNormalQuotient : Claim.sharpNormalQuotient := by
  intro k _ n ι U A mov big
  obtain ⟨P,r,reg⟩ := movingPlane mov big
  exact ⟨P,r,reg,fun _ out _ ↦ moveQuotient mov reg out⟩

end DimensionGrowth
