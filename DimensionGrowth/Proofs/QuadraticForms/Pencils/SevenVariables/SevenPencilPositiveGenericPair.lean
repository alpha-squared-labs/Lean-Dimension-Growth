/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalGenericPair
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundPencil
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilVariableRankCentre
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilCommonRadicalOutput
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen

/-! In seven tangent variables, one independent binary output at rank six,
or two at rank at least four, give the degree-ten physical fixed-pair bound. -/
public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.Pencil
open MovingRadical RegularRadical

theorem sevenPositive_genericPair {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    (P : Pencil k 7) {r : ℕ} (width : r+finrank k P.commonRadical=7) (pos : 0<finrank k P.commonRadical)
    (ind : ∀ a∈P.commonRadical,a≠0 → radicalOutput P a≠0) (F : Poly k 9) (hom : F.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (mask keep : Vec k 2 → Prop) (regular : ∀ t,keep t → regularDirection P t)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h w : Vec k 9) (s : Vec k 2) :
    ‖genericPairTerm ψ F mask keep h w s‖≤4*residueSize k^(5:ℝ) := by
  have rnk (t : Vec k 2) (ht : keep t) : (P.matrix t).rank=r := (rank_iff_kernel P width t).mpr (regular t ht).1
  have active (t : Vec k 2) (ht : keep t) := (regular t ht).2
  have odd : ringChar k≠2 := fun eq ↦ NeZero.ne (2:k) (by simpa using (ringChar.spec k 2).2 (by rw [eq]))
  let Q := residueSize k
  have one : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have pair := genericPairTerm_bound ψ nt odd hom P model mask keep rnk
  by_cases single : finrank k P.commonRadical=1
  · have r6 : r=6 := by omega
    have limit := pair (2*Q) (by positivity) (fun σ nz v ↦ by
      change _≤2*(Fintype.card k:ℝ)
      exact_mod_cast commonCentres_card_le P keep active nz v) h w s
    change _≤2*Q*Q^((7:ℝ)-r/2) at limit
    rw [r6,show (7:ℝ)-(6:ℕ)/2=(4:ℕ) by norm_num,Real.rpow_natCast] at limit
    rw [show (5:ℝ)=(5:ℕ) by norm_num,Real.rpow_natCast]
    change _≤4*Q^5
    exact limit.trans (by nlinarith [pow_nonneg (zero_le_one.trans one) 5])
  have dim := pencil_commonRadical_finrank_of_output P ind
  have four : (4:ℝ)≤r := by exact_mod_cast (show 4≤r by omega)
  have limit := pair 4 (by norm_num) (fun σ nz v ↦ by exact_mod_cast commonCentres_card_four P keep active (by omega) ind nz v) h w s
  change _≤4*Q^((7:ℝ)-r/2) at limit
  apply limit.trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by linarith : (7:ℝ)-r/2≤5)) (by norm_num)

end DimensionGrowth.Pencil
