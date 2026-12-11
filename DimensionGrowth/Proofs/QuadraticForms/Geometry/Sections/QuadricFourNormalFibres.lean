/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularCentreGauss
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-! In the four normal coordinates of the descended section vertex, the
regular two-scalar map is at most two-to-one. Its first coordinate is
quadratic and the other three are recovered linearly. -/

@[expose] public noncomputable section
open Module Matrix Finset
open scoped Classical
namespace DimensionGrowth.QuadricFourNormal
variable {k : Type} [Field k] {N : ℕ}

def coeff (p t : Vec k 4) (b r : k) : k := b*t 0+r*(t+p) 0

def normalValue (p t : Vec k 4) (b r : k) : Vec k 4 :=
  (b*t 0) • t + (r*(t+p) 0) • (t+p)

private theorem univariate (p t : Vec k 4) (b r : k) :
    (coeff p t b r)^2=(b+r)*normalValue p t b r 0-b*r*(p 0)^2 := by
  simp only [coeff,normalValue,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem coordinate (p t : Vec k 4) (b r : k) (i : Fin 4) :
    normalValue p t b r i=coeff p t b r*t i+r*(t 0+p 0)*p i := by
  simp only [normalValue,coeff,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem regular_fibre_card [Fintype k] (odd : ringChar k≠2) (p : Vec k 4) (b r : k)
    (den : b+r≠0) (S : Finset (Vec k 4)) (valid : ∀ t∈S,coeff p t b r≠0) (z : Vec k 4) :
    (S.filter (fun t ↦ normalValue p t b r=z)).card ≤ 2 := by
  classical
  let a := (b+r)*z 0-b*r*(p 0)^2
  let Y := Finset.univ.filter fun c : k ↦ c^2=a
  have le : Y.card≤2 := by
    have eq : (Y.card:ℤ)=quadraticChar k a+1 := by simpa only [Y,Set.toFinset_ofPred] using quadraticChar_card_sqrts odd a
    have two := quadraticChar_isQuadratic k a
    rcases two with h|h|h <;> omega
  apply le_trans _ le
  apply Finset.card_le_card_of_injOn (fun t ↦ coeff p t b r)
  · intro t ht
    have eq := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _,(univariate p t b r).trans (by rw [eq])⟩
  · intro t ht u hu same
    change coeff p t b r=coeff p u b r at same
    have xt := (mem_filter.mp ht).2
    have xu := (mem_filter.mp hu).2
    have ny := valid t (mem_filter.mp ht).1
    have head : t 0=u 0 := by
      apply mul_left_cancel₀ den
      change b*t 0+r*(t 0+p 0)=b*u 0+r*(u 0+p 0) at same
      linear_combination same
    funext i
    apply mul_left_cancel₀ ny
    have eq := congrFun (xt.trans xu.symm) i
    rw [coordinate,coordinate,←same,←head] at eq
    exact add_right_cancel eq

/-- Number of possible normal outputs in the translate of the tangent
image. Surjectivity of the quotient records tangent essentiality. -/
theorem compatible_card [Fintype k] (odd : ringChar k≠2) (M : Mat k N)
    (B : Vec k 4 →ₗ[k] Vec k N) (onto : Function.Surjective (M.mulVecLin.range.mkQ.comp B))
    (p : Vec k 4) (v : Vec k N) (b r : k) (den : b+r≠0) :
    (univ.filter (fun t ↦ coeff p t b r≠0 ∧ v+B (normalValue p t b r)∈M.mulVecLin.range)).card ≤
      2*(Fintype.card k)^(4-(N-M.rank)) := by
  classical
  let W := M.mulVecLin.range
  let L := W.mkQ.comp B
  let Y := univ.filter fun z : Vec k 4 ↦ L z= -W.mkQ v
  let S := univ.filter fun t ↦ coeff p t b r≠0 ∧ v+B (normalValue p t b r)∈W
  obtain ⟨u,hu⟩ := onto (-W.mkQ v)
  have inj (z : Y) : z.val-u ∈ L.ker := by
    change L (z.val-u)=0
    rw [map_sub,show L z.val= -W.mkQ v from (mem_filter.mp z.property).2,hu,sub_self]
  let embed (z : Y) : L.ker := ⟨_,inj z⟩
  have injection : Function.Injective embed := fun x y eq ↦ Subtype.ext (sub_left_inj.mp (Subtype.ext_iff.mp eq))
  have rk := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun] at rk
  have dim := W.finrank_quotient_add_finrank
  rw [show finrank k W=M.rank from Matrix.finrank_range_mulVecLin M,finrank_fin_fun] at dim
  have height : Y.card≤(Fintype.card k)^(4-(N-M.rank)) := by
    have h := Fintype.card_le_of_injective embed injection
    rwa [Fintype.card_coe,Module.card_eq_pow_finrank (K:=k),show finrank k L.ker=4-(N-M.rank) by omega] at h
  apply (Finset.card_le_mul_card_image_of_maps_to (s:=S) (t:=Y) (f:=fun t ↦ normalValue p t b r) ?_ 2 ?_).trans
    (Nat.mul_le_mul_left 2 height)
  · intro t ht
    apply mem_filter.mpr
    refine ⟨mem_univ _,eq_neg_of_add_eq_zero_left ?_⟩
    change W.mkQ (B (normalValue p t b r))+W.mkQ v=0
    rw [add_comm,←map_add,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact (mem_filter.mp ht).2.2
  · exact fun z _ ↦ regular_fibre_card odd p b r den S (fun t ht ↦ (mem_filter.mp ht).2.1) z

end DimensionGrowth.QuadricFourNormal
