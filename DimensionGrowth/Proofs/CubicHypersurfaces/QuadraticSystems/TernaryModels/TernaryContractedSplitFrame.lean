/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeUncontractedLevels
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! A contracted ground line gives a split rank-two pencil member. The
linear forms defining its two factors extend to ground normal coordinates. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem ternaryContracted_splitFrame {k : Type} [Field k] (V : Submodule k (Poly k 3))
    (quad : ∀ Q∈V,Q.IsHomogeneous 2) (contracted : ¬noContractedRadicalLine V) :
    ∃ (P : V) (T : Vec k 3 ≃ₗ[k] Vec k 3),∀ x,eval (T x) P.val=x 0*x 1 := by
  classical
  obtain ⟨W,sub,two,L,lin,nl,div⟩ : ∃ W : Submodule k (Poly k 3),W≤V ∧ 2≤finrank k W ∧
    ∃ L : Poly k 3,L.IsHomogeneous 1 ∧ L≠0 ∧ ∀ Q∈W,L∣Q := by simpa [noContractedRadicalLine] using contracted
  let _ : Module.Finite k W := Submodule.finiteDimensional_of_le (show W≤homogeneousSubmodule (Fin 3) k 2 from fun _ hv ↦ quad _ (sub hv))
  obtain ⟨Q,qw,fresh⟩ := Set.not_subset.mp (show ¬W≤k ∙ (L^2) from fun inc ↦ by
    have sm := Submodule.finrank_mono inc;rw [finrank_span_singleton (pow_ne_zero 2 nl)] at sm;omega)
  obtain ⟨R,eq⟩ := div Q qw
  have top := congrArg (homogeneousComponent 2) (eq.trans (mul_comm ..))
  rw [homogeneousComponent_eq_self (quad Q (sub qw)),component_mul_form lin] at top
  obtain ⟨a,la⟩ := homogeneous_one lin
  obtain ⟨b,rb⟩ := homogeneous_one (homogeneousComponent_mem 1 R)
  have shape : Q=linForm b*linForm a := by simpa only [ite_eq_left (by decide : 1≤2),Nat.reduceSub,rb,la] using top
  let pair : Fin 2 → Vec k 3 := ![b,a]
  have ind : LinearIndependent k pair := linearIndependent_fin2.mpr ⟨by
    intro z;exact nl (by simp [la,show a=0 from z,linForm]),by
    intro s same
    have l : linForm b=C s*linForm a := by
      rw [←show s • a=b from same]
      simp [linForm,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
    apply fresh (Submodule.mem_span_singleton.mpr ⟨s,?_⟩)
    rw [shape,l,la,smul_eq_C_mul,pow_two,mul_assoc]⟩
  let W₀ := Submodule.span k (Set.range pair)
  have dim : finrank k W₀=2 := (finrank_span_eq_card ind).trans (Fintype.card_fin _)
  obtain ⟨d,nd⟩ := SetLike.exists_notMem_of_ne_top W₀ (by intro e;rw [e,finrank_top,finrank_fin_fun] at dim;omega)
  let A : Mat k 3 := Matrix.of (Fin.snoc pair d)
  have full : A.rank=3 := by rw [←A.finrank_span_range_row];exact (finrank_span_eq_card (ind.finSnoc nd)).trans (Fintype.card_fin _)
  have onto := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (show A.rank=Fintype.card (Fin 3) from full)
  let S := LinearEquiv.ofBijective A.mulVecLin ⟨LinearMap.injective_iff_surjective.mpr onto,onto⟩
  refine ⟨⟨Q,sub qw⟩,S.symm,?_⟩
  intro x
  have ba : b ⬝ᵥ S.symm x=x 0 := congrFun (S.apply_symm_apply x) 0
  have aa : a ⬝ᵥ S.symm x=x 1 := congrFun (S.apply_symm_apply x) 1
  change eval (S.symm x) Q=_
  rw [shape,map_mul]
  simpa only [linForm,map_sum,map_mul,eval_C,eval_X,dotProduct] using congrArg₂ (·*·) ba aa

end DimensionGrowth
