/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankThreeLifts
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryBaseFreeCoordinates

/-! Coordinate invariance of the full-rank centre. An invertible
change of three normal coordinates acts on the six Veronese
coordinates by symmetric matrix congruence. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k]

private def readSymmetric : Mat k 3 →ₗ[k] Vec k 6 where
  toFun A := ![A 0 0,A 0 1,A 0 2,A 1 1,A 1 2,A 2 2]
  map_add' _ _ := by ext i;fin_cases i <;> rfl
  map_smul' _ _ := by ext i;fin_cases i <;> rfl

private theorem squareChange (S : Vec k 3 ≃ₗ[k] Vec k 3) :
    ∃ E : Vec k 6 ≃ₗ[k] Vec k 6,(∀ x,E (sixTernarySquare x)=sixTernarySquare (S x)) ∧
      ∀ y,(sixTernarySymmetric (E y)).rank=(sixTernarySymmetric y).rank := by
  let P := S.toLinearMap.toMatrix'
  have unit : IsUnit P := Matrix.mulVec_injective_iff_isUnit.mp (fun x y h ↦ S.injective (by
    simpa only [P,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap] using h))
  have ut : IsUnit Pᵀ := (Matrix.isUnit_transpose P).mpr unit
  let D := readSymmetric.comp (centreCongruence P)
  have read (y : Vec k 6) : sixTernarySymmetric (D y)=P*sixTernarySymmetric y*Pᵀ := by
    let B := P*sixTernarySymmetric y*Pᵀ
    have sym : Bᵀ=B := by
      simp only [B,transpose_mul,transpose_transpose,(symmetricEntries_symm y).eq,Matrix.mul_assoc]
    change sixTernarySymmetric (readSymmetric B)=B
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact congrFun (congrFun sym _) _
  have inj : Function.Injective D := by
    intro u v h
    apply sixTernarySymmetric_injective
    apply unit.mul_right_inj.mp
    apply ut.mul_left_inj.mp
    rw [←read,←read,h]
  let E := LinearEquiv.ofBijective D ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩
  refine ⟨E,fun x ↦ sixTernarySymmetric_injective ?_,fun y ↦ ?_⟩
  · change sixTernarySymmetric (D _)=_
    rw [read,sixTernarySymmetric_square,sixTernarySymmetric_square,mul_vecMulVec,vecMulVec_mul,vecMul_transpose]
    simp only [P,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap]
  · change (sixTernarySymmetric (D y)).rank=_
    rw [read,Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp ut),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp unit)]

theorem fiveTernary_fullRankCentre_change (M N : NormalForms k 3 5)
    (S : Vec k 3 ≃ₗ[k] Vec k 3) (T : Vec k 5 ≃ₗ[k] Vec k 5)
    (values : ∀ x,N.mapValue x=T (M.mapValue (S x))) (rank : ternaryFullRankCentre M) :
    ternaryFullRankCentre N := by
  obtain ⟨L,c,onto,ker,read,full⟩ := rank
  obtain ⟨E,square,preserve⟩ := squareChange S
  let J := T.toLinearMap.comp (L.comp E.toLinearMap)
  have jc : L c=0 := (show c∈L.ker from ker ▸ Submodule.mem_span_singleton_self c)
  refine ⟨J,E.symm c,T.surjective.comp (onto.comp E.surjective),?_,?_,?_⟩
  · ext z
    change T (L (E z))=0 ↔ z∈k ∙ E.symm c
    rw [T.map_eq_zero_iff,Submodule.mem_span_singleton]
    constructor
    · intro h
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (ker ▸ (show E z∈L.ker from h))
      exact ⟨a,E.injective (by rw [map_smul,E.apply_symm_apply,ha])⟩
    · rintro ⟨a,rfl⟩
      rw [map_smul,E.apply_symm_apply,map_smul,jc,smul_zero]
  · intro x
    change T (L (E (sixTernarySquare x)))=N.mapValue x
    rw [square,read,values]
  · simpa only [E.apply_symm_apply] using (preserve (E.symm c)).symm.trans (by rwa [E.apply_symm_apply])

end DimensionGrowth
