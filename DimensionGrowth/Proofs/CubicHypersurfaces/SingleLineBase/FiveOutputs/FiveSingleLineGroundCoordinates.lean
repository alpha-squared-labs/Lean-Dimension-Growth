/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineKernelCount
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputOriginalHeight

/-! Four rational normal coordinates adapted to the free, radical,
and base spaces of the small-image single-line model. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.FiveSingleLine

theorem normalCoordinates {k : Type} [Field k] {n : ℕ} {S R T : Submodule k (Vec k n)}
    (sr : S≤R) (rt : R≤T) (ds : finrank k S+4=n) (dr : finrank k R+3=n) (dt : finrank k T+2=n) :
    ∃ N : Vec k n →ₗ[k] Vec k 4,Function.Surjective N ∧ N.ker=S ∧
      (∀ v,v∈R ↔ Fin.tail (N v)=0) ∧ (∀ v,v∈T ↔ N v 1=0 ∧ N v 2=0) := by
  obtain ⟨_,w,_,_,kw⟩ := relativeHyperplane_equation sr (by omega)
  obtain ⟨_,z,_,_,kz⟩ := relativeHyperplane_equation rt (by omega)
  have dim := T.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at dim
  let b := (finBasisOfFinrankEq k (Vec k n ⧸ T) (show finrank k (Vec k n ⧸ T)=2 by omega)).equivFun
  let B := b.toLinearMap.comp T.mkQ
  let N := LinearMap.pi ![w, (LinearMap.proj 0).comp B,(LinearMap.proj 1).comp B,z]
  have base (v) : v∈T ↔ N v 1=0 ∧ N v 2=0 := by
    have eq : v∈T ↔ B v=0 := by
      change v∈T ↔ b (T.mkQ v)=0
      rw [b.map_eq_zero_iff,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    rw [eq]
    exact ⟨fun h ↦ ⟨congrFun h 0,congrFun h 1⟩,fun ⟨x,y⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩
  have rad (v) : v∈R ↔ Fin.tail (N v)=0 := by
    rw [←kz,Submodule.mem_inf,base]
    exact ⟨fun ⟨⟨x,y⟩,a⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption,
      fun h ↦ ⟨⟨congrFun h 0,congrFun h 1⟩,congrFun h 2⟩⟩
  have ker : N.ker=S := by
    ext v
    rw [←kw,Submodule.mem_inf,rad]
    change N v=0 ↔ Fin.tail (N v)=0 ∧ w v=0
    exact ⟨fun h ↦ ⟨funext fun i ↦ congrFun h i.succ,congrFun h 0⟩,
      fun ⟨t,h⟩ ↦ funext (Fin.cases h (congrFun t))⟩
  have rank := N.finrank_range_add_finrank_ker
  rw [ker,finrank_fin_fun] at rank
  have top : N.range=⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_fin_fun];omega)
  exact ⟨N,LinearMap.range_eq_top.mp top,ker,rad,base⟩

end DimensionGrowth.FiveSingleLine
