/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
public import DimensionGrowth.Sharp.OffRectangle
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FrameSectionPoints. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpSeven


variable {K : Type} [Field K] [NumberField K] {u n : ℕ}

set_option maxHeartbeats 600000 in
theorem offSaving (n : ℕ) (hu : 2 ≤ u) (cub : ∀ η > (0:ℝ), varietyEstimate K (u+1) 3 (· = u) η)
    (η : ℝ) (pos : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F : Poly (Alg K) n) (U : Submodule K (Vec K n)),
      F.IsHomogeneous 3 → finrank K U = u+2 → (∃ z ∈ baseSpace U, eval z F ≠ 0) →
      ∀ B ≥ (2:ℝ), ∀ T ≥ (1:ℝ), T ≤ B → T ≤ relMinimum U 2 →
      CardBound (atHeight (sectionOffLinearComponents K F (baseSpace U) u) B)
        (C*B^((u:ℝ)+η)/T) := by
  obtain ⟨c,hc,coord⟩ := secondMinimumBox K n (u+2) (by omega)
  obtain ⟨d,hd,bound⟩ := offRectangle hu cub η pos
  refine ⟨d*c^η*c^u,by positivity,?_⟩
  rintro F U hom rk ⟨z,hz,nz⟩ B hB T hT tb big
  have tp := zero_lt_one.trans_le hT
  have bp := tp.trans_le tb
  have bc := le_mul_of_one_le_left bp.le hc
  obtain ⟨b,fit⟩ := coord U rk
  let L := frameEmbedding b
  have im : L.range = U := by
    rw [show L = frameEmbedding b from rfl,frameEmbedding,LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr b.equivFun.symm.surjective),Submodule.range_subtype]
  let G := linearPullback (liftMap L) F
  have gh := homogeneous_linearPullback (liftMap L) hom
  have fam : cone K u G ∈ offFamily K u := by
    obtain ⟨y,hy⟩ : z ∈ (liftMap L).range := (extendRange im rk).1.symm ▸ hz
    exact ⟨G,gh,⟨y,by rw [show G = _ from rfl,eval_linearPullback,hy]; exact nz⟩,rfl⟩
  let pts := atHeight (sectionOffLinearComponents K F (baseSpace U) u) B
  let A := cone K u G ∩ rectBox (secondBox (u+2) (c*B) (c*B/T))
  have lift (p : pts) : ∃ y ∈ A, ∃ h : L y ≠ 0, Projectivization.mk K (L y) h = p.val := by
    have mem : p.val ∈ linearPoints U := by
      change p.val.rep ∈ U
      exact (show planeFieldPoints K (baseSpace U) = U from planeFieldPoints_extension U) ▸
        (show p.val.rep ∈ planeFieldPoints K (baseSpace U) from p.property.1.1)
    let x : U := ⟨p.val.rep,mem⟩
    let v := b.equivFun x
    have eq : L v = p.val.rep := congrArg Subtype.val (b.equivFun.symm_apply_apply x)
    have ov : off G ⊤ u v := off_pullback im rk (eq.symm ▸ p.property.1.2)
    obtain ⟨s,box⟩ := fit T hT big p.val mem B p.property.2
    have le : L ((s:K) • v) = (s:K) • p.val.rep := by rw [map_smul,eq]
    refine ⟨_,⟨fun _ ↦ off_smul gh ov s.ne_zero,box⟩,le.symm ▸ smul_ne_zero s.ne_zero p.val.rep_ne_zero,?_⟩
    exact ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨(s:K),le.symm⟩).trans p.val.mk_rep
  choose y hy ok eq using lift
  let f (p : pts) : A := ⟨y p,hy p⟩
  have inj : Function.Injective f := by
    intro p q h
    have same : y p = y q := congrArg Subtype.val h
    exact Subtype.ext ((eq p).symm.trans (((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      ⟨1,by rw [one_smul,same]⟩).trans (eq q)))
  obtain ⟨finite,card⟩ := bound _ fam (c*B) (hB.trans bc) T hT (tb.trans bc)
  let _ := finite.fintype
  refine ⟨Finite.of_injective f inj,(Nat.cast_le.mpr (Nat.card_le_card_of_injective f inj)).trans
    (card.trans ?_)⟩
  rw [div_pow,Real.mul_rpow (by positivity : 0 ≤ c) bp.le,mul_pow,Real.rpow_add bp,Real.rpow_natCast]
  calc
    _ ≤ d*(c^η*B^η)*(c^u*B^u/T^2)*T := by gcongr
    _ = _ := by field_simp

end DimensionGrowth.SharpSeven
