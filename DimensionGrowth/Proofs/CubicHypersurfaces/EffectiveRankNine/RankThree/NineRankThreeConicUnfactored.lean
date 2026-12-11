/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicBinaryTest
import Mathlib.FieldTheory.ChevalleyWarning

/-! Restricting any linear factor to the binary complement gives a
nonzero rational zero, where the three Veronese coordinates cannot vanish. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open RegularRadical
variable {k : Type} [Field k] [Fintype k] {M : Mat k 6} {B : Fin 6 → Poly k 3}

theorem QuadricConicFrame.unfactored (V : QuadricConicFrame M B) (L : Poly k 3) (hom : L.IsHomogeneous 1) :
    ∃ Q∈(quadricRadicalOutputMap M B).range,¬L∣Q := by
  let P := linearPullback V.binaryLift L
  have ph := homogeneous_linearPullback V.binaryLift hom
  let Z := {r : Vec k 2 // eval r P=0}
  have dvd : ringChar k∣Nat.card Z := by
    simpa only [Nat.card_eq_fintype_card] using char_dvd_card_solutions (ringChar k) (f:=P)
      ((ph.totalDegree_le.trans_lt (by decide : 1<2)).trans_eq (Fintype.card_fin 2).symm)
  obtain ⟨r,nr⟩ : ∃ r : Z,r.val≠0 := by
    by_contra! van
    have atZero : eval (0:Vec k 2) P=0 := by simpa only [zero_smul,pow_one,zero_mul] using ph.eval_smul (0:k) (0:Vec k 2)
    let : Unique Z := {default:=⟨0,atZero⟩,uniq:=fun r ↦ Subtype.ext (van r)}
    rw [Nat.card_unique] at dvd
    exact (CharP.char_is_prime k _).not_dvd_one dvd
  have zero := (eval_linearPullback V.binaryLift r.val L).symm.trans r.property
  by_contra! fac
  have vanish (i : Fin 3) : veronese r.val i=0 := by
    obtain ⟨H,f⟩ := fac _ ⟨V.axes i,rfl⟩
    have val := V.output (V.binaryLift r.val) i
    rw [f,map_mul,zero,zero_mul,V.binaryLift_apply,V.coordinates.apply_symm_apply,Fin.tail_cons] at val
    exact val.symm
  exact nr (funext fun i ↦ Fin.cases (sq_eq_zero_iff.mp (vanish 0)) (fun j ↦ by fin_cases j;exact sq_eq_zero_iff.mp (vanish 2)) i)

end DimensionGrowth
