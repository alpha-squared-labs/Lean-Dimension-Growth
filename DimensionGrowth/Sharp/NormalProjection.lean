/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.NormalCancel
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m : ℕ} {ι : Type} {U : Ultrafilter ι}
  {A : ι → Submodule k (Vec k n)}

def dualRows (L : Vec k m →ₗ[k] Vec k n) : Vec k n →ₗ[k] Vec k m :=
  (dotProductEquiv k _).symm.toLinearMap.comp
    (L.dualMap.comp (dotProductEquiv k _).toLinearMap)

theorem dualDot (L : Vec k m →ₗ[k] Vec k n) (a : Vec k n) (x : Vec k m) :
    dualRows L a ⬝ᵥ x = a ⬝ᵥ L x := by
  change dotProductEquiv k _ ((dotProductEquiv k _).symm (L.dualMap (dotProductEquiv k _ a))) x = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem restrictRows {h : Vec k (n+1)} (ne : h ≠ 0) :
    ∃ L : Vec k n →ₗ[k] Vec k (n+1), Function.Injective L ∧
      L.range = (dotProductEquiv k _ h).ker ∧ Function.Surjective (dualRows L) ∧
      (dualRows L).ker = k ∙ h := by
  let H := (dotProductEquiv k _ h).ker
  have dim : finrank k H = n := by
    have eq := Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr ne)
    rw [finrank_fin_fun] at eq
    exact Nat.add_right_cancel eq
  let e : Vec k n ≃ₗ[k] H := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fin_fun,dim])
  let L := H.subtype.comp e.toLinearMap
  have inj : Function.Injective L := H.subtype_injective.comp e.injective
  have ran : L.range = H := by simp [L,LinearMap.range_comp]
  have sur : Function.Surjective (dualRows L) :=
    (dotProductEquiv k _).symm.surjective.comp
      ((LinearMap.dualMap_surjective_iff.mpr inj).comp (dotProductEquiv k _).surjective)
  refine ⟨L,inj,ran,sur,?_⟩
  have ker : h ∈ (dualRows L).ker := by
    rw [LinearMap.mem_ker]
    apply (dotProductEquiv k _).injective
    rw [map_zero]
    apply LinearMap.ext
    intro x
    exact (dualDot L h x).trans (show h ⬝ᵥ L x = 0 from (e x).property)
  have rk := (dualRows L).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
  exact (rankOneSpan ker ne (by omega)).symm

theorem twoChoose {S P : Submodule k (Vec k n)} (dim : finrank k S = 2)
    (out : ¬ S ≤ P) (G : Poly k n) (nz : G ≠ 0) [Infinite k] :
    ∃ a ∈ S, ∃ h ∈ S, h ∉ P ∧ a ∉ k ∙ h ∧ S = (k ∙ h) ⊔ (k ∙ a) ∧
      ∃ z, h ⬝ᵥ z = 0 ∧ eval z G ≠ 0 := by
  have choose : ∃ a ∈ S, a ≠ (0 : Vec k n) ∧ S ⊓ P ≤ k ∙ a := by
    by_cases bot : S ⊓ P = ⊥
    · obtain ⟨a,ha,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show S ≠ ⊥ by
        intro eq;rw [eq,finrank_bot] at dim;omega)
      exact ⟨a,ha,na,bot.trans_le bot_le⟩
    obtain ⟨a,ha,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
    exact ⟨a,ha.1,na,(rankOneSpan ha na (smallMeet dim out)).ge⟩
  obtain ⟨a,ha,na,cap⟩ := choose
  obtain ⟨z,hz⟩ : ∃ z, eval z (linForm a * G) ≠ 0 := by
    by_contra! van
    exact mul_ne_zero (linNz na) nz (MvPolynomial.funext fun z ↦ (van z).trans (map_zero _).symm)
  rw [map_mul,evLin] at hz
  have az := left_ne_zero_of_mul hz
  obtain ⟨b,hb,nb⟩ : ∃ b ∈ S, b ∉ k ∙ a := by
    by_contra! all
    have le : S ≤ k ∙ a := fun b mem ↦ all b mem
    have small := Submodule.finrank_mono le
    rw [dim,finrank_span_singleton na] at small
    omega
  let h := b - ((b ⬝ᵥ z)/(a ⬝ᵥ z)) • a
  have mem : h ∈ S := S.sub_mem hb (S.smul_mem _ ha)
  have val : h ⬝ᵥ z = 0 := by
    unfold h
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ az,sub_self]
  have outside : h ∉ P := by
    intro hp
    have u := cap (show h ∈ S ⊓ P from ⟨mem,hp⟩)
    apply nb
    simpa [h] using (k ∙ a).add_mem u (Submodule.smul_mem _ ((b ⬝ᵥ z)/(a ⬝ᵥ z))
      (Submodule.mem_span_singleton_self a))
  have ne : h ≠ 0 := by intro eq;exact outside (eq.symm ▸ P.zero_mem)
  have sep : a ∉ k ∙ h := by
    rintro hv
    obtain ⟨r,e⟩ := Submodule.mem_span_singleton.mp hv
    exact az (by rw [← e,smul_dotProduct,val,smul_zero])
  refine ⟨a,ha,h,mem,outside,sep,?_,z,val,right_ne_zero_of_mul hz⟩
  exact (Submodule.eq_of_le_of_finrank_le (sup_le ((Submodule.span_singleton_le_iff_mem ..).mpr mem)
    ((Submodule.span_singleton_le_iff_mem ..).mpr ha)) (by rw [twoSpan ne sep,dim])).symm

end DimensionGrowth.SharpTest

