/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicLines
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveBinaryLevel
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveBinaryDirection
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalFibres
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreEssential
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalPairBound
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointCrossRank
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Three independent active quadrics on a binary quotient exhaust its
quadratic forms. When the original y varies along the common kernel,
the compatible locus has at most four parallel lines, including level zero. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem nineRankThree_conicTransverse_lines {k : Type} [Field k] [Fintype k]
    (M : Mat k 6) (sym : M.IsSymm) (rank : M.rank=3) (B : Fin 6 → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (essential : quadricZeroCentreTangentEssential M B)
    (axis : ∀ (a : M.mulVecLin.ker) (t : Vec k 3),eval t (quadricRadicalOutputMap M B a)=
      eval (flagTailLift (Fin.tail t)) (quadricRadicalOutputMap M B a)) (σ : k) (ns : σ≠0) (v : Vec k 6) :
    ∃ Y : Finset (Vec k 2),Y.card≤4 ∧ ∀ t : Vec k 3,
      v+σ • quadricZeroCentreOutputs B t∈M.mulVecLin.range ↔ Fin.tail t∈Y := by
  let L := (linearPullback (flagTailLift (k:=k))).toLinearMap.comp (quadricRadicalOutputMap M B)
  have inject : Function.Injective L := LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr (fun a ha ↦ by
    apply Subtype.ext
    apply essential a.val a.property
    intro t
    change a.val ⬝ᵥ quadricZeroCentreOutputs B t=0
    rw [←quadricRadicalOutput_eval,axis,←eval_linearPullback]
    change eval (Fin.tail t) (L a)=0
    rw [ha,map_zero])
  let H := homogeneousSubmodule (Fin 2) k 2
  have sub : L.range≤H := by
    rintro _ ⟨a,rfl⟩
    apply homogeneous_linearPullback
    exact quadricRadicalOutput_homogeneous M B bh _ ⟨a,rfl⟩
  have eq : L.range=H := Submodule.eq_of_le_of_finrank_eq sub (by
    have dim := M.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,rank,Module.finrank_fin_fun] at dim
    rw [LinearMap.finrank_range_of_inj inject,show finrank k H=3 from by rw [show H=_ from rfl,TauCeti.finrank_homogeneousSubmodule_fin_two]]
    omega)
  let Y := univ.filter (fun z : Vec k 2 ↦ ∀ a : M.mulVecLin.ker,a.val ⬝ᵥ v+σ*eval z (L a)=0)
  have compat (t : Vec k 3) : v+σ • quadricZeroCentreOutputs B t∈M.mulVecLin.range ↔ Fin.tail t∈Y := by
    rw [show Fin.tail t∈Y ↔ _ from mem_filter, and_iff_right (mem_univ _)]
    change (∃ x,M *ᵥ x=v+σ • quadricZeroCentreOutputs B t) ↔ _
    rw [←endpointQuadratic_compatibility_iff M sym]
    have coeff (a : M.mulVecLin.ker) : (v+σ • quadricZeroCentreOutputs B t) ⬝ᵥ a.val=a.val ⬝ᵥ v+σ*eval (Fin.tail t) (L a) := by
      rw [dotProduct_comm,dotProduct_add,dotProduct_smul,smul_eq_mul,←quadricRadicalOutput_eval,axis]
      rw [show L a=linearPullback flagTailLift (quadricRadicalOutputMap M B a) from rfl,eval_linearPullback]
    exact ⟨fun h a ↦ (coeff a) ▸ h a.val a.property,fun h a ha ↦ (coeff ⟨a,ha⟩).trans (h ⟨a,ha⟩)⟩
  refine ⟨Y,?_,compat⟩
  by_cases used : Y.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp used]
  obtain ⟨t,ht⟩ := used
  let grid := ({![t 0,t 1],![t 0,-t 1],![-t 0,t 1],![-t 0,-t 1]} : Finset (Vec k 2))
  have cap : grid.card≤4 := (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans
    (Nat.add_le_add_right (card_le_two ..) 1)) 1)
  apply (card_le_card (t:=grid) ?_).trans cap
  intro z hz
  have sq (i : Fin 2) : (z i)^2=(t i)^2 := by
    have h : (X i^2 : Poly k 2)∈H := isHomogeneous_X_pow .. 
    obtain ⟨a,id⟩ : (X i^2 : Poly k 2)∈L.range := eq.symm ▸ h
    have h₁ := (mem_filter.mp hz).2 a
    have h₂ := (mem_filter.mp ht).2 a
    rw [id,map_pow,eval_X] at h₁ h₂
    exact mul_left_cancel₀ ns (add_left_cancel (h₁.trans h₂.symm))
  have rep : z=![z 0,z 1] := by ext i;fin_cases i <;> rfl
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq 0) with h|h <;> rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq 1) with j|j <;>
    rw [rep,h,j] <;> simp [grid]

end DimensionGrowth
