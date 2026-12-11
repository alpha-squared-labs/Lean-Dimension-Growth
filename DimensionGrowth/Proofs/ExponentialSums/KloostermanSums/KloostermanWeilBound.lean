/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanWeakBound
public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanQuadraticLift
import Mathlib.Tactic

/-! The sharp Kloosterman bound by passage to quadratic extensions.
The set of normalized absolute values in one characteristic is bounded.
The quadratic lifting identity bounds the square of each member by two
plus the supremum of the same set. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth

/-- Normalized triangle inequality for the quadratic lift of a character sum. -/
theorem quadraticLift_norm {q : ℕ} (qp : 0<q) {S T : ℂ}
    (lift : ‖T+S^2‖ ≤ 2*(q:ℝ)) :
    (‖S‖/Real.sqrt q)^2 ≤ 2+‖T‖/(q:ℝ) := by
  have scale : (0:ℝ)<q := by exact_mod_cast qp
  rw [div_pow,Real.sq_sqrt scale.le,←norm_pow]
  calc
    _ ≤ (‖T+S^2‖+‖T‖)/(q:ℝ) := by
      apply div_le_div_of_nonneg_right _ scale.le
      calc
        ‖S^2‖ = ‖(T+S^2)-T‖ := congrArg norm (by abel)
        _ ≤ _ := norm_sub_le _ _
    _ ≤ (2*(q:ℝ)+‖T‖)/(q:ℝ) := div_le_div_of_nonneg_right (add_le_add lift le_rfl) scale.le
    _ = _ := by field_simp

/-- If every nonnegative normalized sum can be quadratically lifted in
a bounded family, the uniform sharp constant is two. -/
theorem quadraticLift_sup_bound {V : Set ℝ} {x : ℝ} (hx : x∈V) (nonneg : 0≤x)
    (bounded : BddAbove V) (squared : ∀ a∈V, a^2≤2+sSup V) : x≤2 := by
  let m := sSup V
  have maxBound : m ≤ Real.sqrt (2+m) := csSup_le ⟨x,hx⟩ fun a inside ↦
    Real.le_sqrt_of_sq_le (squared a inside)
  have xm : x ≤ m := le_csSup bounded hx
  have mpos : 0≤m := nonneg.trans xm
  apply xm.trans
  have square := (Real.le_sqrt mpos (by linarith : 0≤2+m)).mp maxBound
  by_contra! h
  nlinarith only [square,mul_pos (sub_pos.mpr h) (by linarith : 0<m+1)]

/-- The ordinary two-pole Kloosterman sum at every nonzero parameter
over an odd finite field has absolute value at most 2√q, uniformly in
the characteristic, field, parameter and nontrivial additive character. -/
theorem kloosterman_weilBound {k : Type} [Field k] [Fintype k] [DecidableEq k]
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (z : k) (nz : z≠0) :
    ‖kloostermanSum ψ 1 z‖ ≤ 2*Real.sqrt (residueSize k) := by
  let p := ringChar k
  let V := {a : ℝ | ∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : DecidableEq L)
    (χ : AddChar L ℂ) (b : L), ringChar L=p ∧ χ≠1 ∧ b≠0 ∧
      a=‖kloostermanSum χ 1 b‖/Real.sqrt (residueSize L)}
  let value := ‖kloostermanSum ψ 1 z‖/Real.sqrt (residueSize k)
  have member : value∈V := ⟨k,inferInstance,inferInstance,inferInstance,ψ,z,rfl,nt,nz,rfl⟩
  obtain ⟨C,weak⟩ := kloosterman_fixedCharacteristic p (CharP.char_is_prime k p) odd
  have pos (L : Type) [Field L] [Fintype L] : 0<Real.sqrt (residueSize L) := by
    exact Real.sqrt_pos.mpr (by unfold residueSize; exact_mod_cast (Fintype.card_pos (α:=L)))
  have bounded : BddAbove V := by
    refine ⟨C,?_⟩
    rintro _ ⟨L,_,_,_,χ,b,char,nχ,nb,rfl⟩
    exact (div_le_iff₀ (pos L)).mpr (weak L char χ nχ b nb)
  let m := sSup V
  have squared {a : ℝ} (h : a∈V) : a^2 ≤ 2+m := by
    obtain ⟨L,_,_,_,χ,b,char,nχ,nb,rfl⟩ := h
    obtain ⟨E,_,_,_,η,c,ext,size,nη,nc,lift⟩ := kloosterman_quadraticLift L χ nχ (char ▸ odd) b nb
    have lifted : ‖kloostermanSum η 1 c‖/Real.sqrt (residueSize E)∈V :=
      ⟨E,inferInstance,inferInstance,inferInstance,η,c,ext.trans char,nη,nc,rfl⟩
    have high := le_csSup bounded lifted
    have root : Real.sqrt (residueSize E) = (Fintype.card L : ℝ) := by
      simp only [residueSize,size,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)]
    rw [root] at high
    have bound : ‖kloostermanSum η 1 c+(kloostermanSum χ 1 b)^2‖ ≤ 2*(Fintype.card L : ℝ) := by
      rw [lift,norm_mul,Complex.norm_natCast]; norm_num
    exact (quadraticLift_norm (Fintype.card_pos (α:=L)) bound).trans (add_le_add le_rfl high)
  exact (div_le_iff₀ (pos k)).mp (quadraticLift_sup_bound member
    (div_nonneg (norm_nonneg _) (pos k).le) bounded fun _ ↦ squared)

/-- The quadratic-radical identity, the Salié estimate and the sharp
ordinary Kloosterman estimate give the entire scalar-sum input. -/
theorem quadraticAndScalarSums_proved : Claim.quadraticAndScalarSums := by
  intro k _ _ _ ψ nt odd
  exact ⟨fun _ A v sym ↦ quadratic_rank_radical ψ nt odd A sym v,
    scalarSums_of_kloosterman ψ nt odd (kloosterman_weilBound ψ nt odd)⟩

end DimensionGrowth
