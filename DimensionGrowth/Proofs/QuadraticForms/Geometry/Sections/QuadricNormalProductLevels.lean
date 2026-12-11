/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount

/-! A nonzero level of a product of two linear forms has at most
2q³ points in four variables and at most 2q² on any linear hyperplane. -/
public noncomputable section
open Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.QuadricFourNormal
variable {k : Type} [Field k] [Fintype k]

theorem product_level {d : ℕ} (Y ℓ : Dual k (Vec k (d+1))) {c : k} (nz : c≠0) :
    {t : Vec k (d+1) | Y t*ℓ t=c}.ncard ≤ 2*(Fintype.card k)^d := by
  obtain ⟨a,ea⟩ := (dotProductEquiv k (Fin (d+1))).surjective Y
  obtain ⟨b,eb⟩ := (dotProductEquiv k (Fin (d+1))).surjective ℓ
  let P := linForm a*linForm b-C c
  have val (t : Vec k (d+1)) : eval t P=Y t*ℓ t-c := by
    rw [show P=_ from rfl,map_sub,map_mul,eval_C,←ea,←eb]
    simp [linForm,dotProductEquiv,dotProduct]
  have lin (v : Vec k (d+1)) : (linForm v).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun i _ ↦ (isHomogeneous_X k i).C_mul _)
  have pro : P≠0 := by
    intro eq
    have at0 := val 0
    simp [eq,nz] at at0
  have deg : P.totalDegree≤2 := (totalDegree_sub _ _).trans (max_le ((lin a).mul (lin b)).totalDegree_le (by simp))
  have same : {t | Y t*ℓ t=c}={t | eval t P=0} := Set.ext fun t ↦ by simp [val,sub_eq_zero]
  rw [same]
  exact (finiteFieldPolynomial_zeroCard P pro).trans (Nat.mul_le_mul_right _ deg)

theorem product_level_cut (Y ℓ g : Dual k (Vec k 4)) (ng : g≠0) {c : k} (nz : c≠0) :
    {t : Vec k 4 | Y t*ℓ t=c ∧ g t=0}.ncard≤2*(Fintype.card k)^2 := by
  have onto : Function.Surjective g := surjective_of_ne_zero_of_finrank_eq_one (finrank_self k) ng
  have dim := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_self,finrank_fin_fun] at dim
  let E : Vec k 3 ≃ₗ[k] g.ker := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fin_fun];omega)
  let T := g.ker.subtype.comp E.toLinearMap
  let V := {x : Vec k 3 | Y (T x)*ℓ (T x)=c}
  have img : {t : Vec k 4 | Y t*ℓ t=c ∧ g t=0}=T '' V := by
    ext t
    constructor
    · rintro ⟨eq,hg⟩
      obtain ⟨x,hx⟩ := E.surjective (⟨t,hg⟩ : g.ker)
      have same : T x=t := congrArg Subtype.val hx
      exact ⟨x,(show Y (T x)*ℓ (T x)=c by rwa [same]),same⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,(E x).property⟩
  rw [img]
  exact (Set.ncard_image_le (Set.toFinite V)).trans (product_level (d:=2) (Y.comp T) (ℓ.comp T) nz)

end DimensionGrowth.QuadricFourNormal
