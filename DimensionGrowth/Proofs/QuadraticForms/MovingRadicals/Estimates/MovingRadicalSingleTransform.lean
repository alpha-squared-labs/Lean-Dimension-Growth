/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalSingleTransform
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalSingleTransform
import all DimensionGrowth.Proofs.Fourier.ScalarDilation.CenteredScalarPieces

/-! Single transforms on the actual moving-radical endpoint. A nonzero
radical output at every retained direction fixes the scalar. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil
variable {k : Type} [Field k] [Fintype k] {N r : ℕ}

@[expose] def endpoint (O : Set (Vec k 2)) : Set (Vec k (N+2)) := back ⁻¹' O

/-- At a generic rank-r endpoint the sum costs at most q^(N+2−r/2),
and at most q^(N+1−r/2) if the radical output determines the scalar. -/
theorem singleTransform (P : Pencil k N) (O : Set (Vec k 2)) (active : Bool)
    (rank : ∀ t∈O,(P.matrix t).rank=r)
    (live : active=true → ∀ t∈O,∃ a,(P.matrix t) *ᵥ a=0 ∧ dot (fun i ↦ eval t (P.b i)) a≠0)
    (F : Poly k (N+2))
    (model : ∀ x t, eval (Fin.append x t) F = quad (P.matrix t) x +
      dot (fun i ↦ eval t (P.b i)) x + eval t P.C)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (l : Vec k (N+2)) :
    ‖singleFT ψ (centered F (endpoint O)) l‖ ≤
      residueSize k^((N:ℝ)+(if active then 1 else 2)-r/2) := by
  classical
  let q := residueSize k
  have pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let v := front (m:=N) (n:=2) l
  let w := back (m:=N) (n:=2) l
  have freq (x : Vec k N) (t : Vec k 2) : dot l (Fin.append x t) = dot v x + dot w t := by
    simp [v,w,dot,Fin.sum_univ_add,front,back]
  have mem (x : Vec k N) (t : Vec k 2) : Fin.append x t∈endpoint O ↔ t∈O := by
    change back (Fin.append x t)∈O ↔ _
    rw [show back (Fin.append x t)=t from funext (Fin.append_right x t)]
  let power : ℝ := (N:ℝ)-r/2
  let c : ℝ := if active then 1 else q
  unfold singleFT
  rw [← (Fin.appendEquiv (α:=k) N 2).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  apply (norm_sum_le ..).trans
  have each (t : Vec k 2) :
      ‖∑ x : Vec k N, centered F (endpoint O) (Fin.append x t) *
        ψ (dot l (Fin.append x t))‖ ≤ q⁻¹ * (c*q^power) := by
    by_cases keep : t∈O
    · have size := rank t keep
      have term (x : Vec k N) : centered F (endpoint O) (Fin.append x t) *
          ψ (dot l (Fin.append x t)) = (Fintype.card k : ℂ)⁻¹ * ∑ σ : k,
            if σ = 0 then 0 else ψ (σ * eval (Fin.append x t) F + dot v x + dot w t) := by
        rw [centered_point_scalars ψ nt F _ _ ((mem x t).mpr keep),mul_assoc,Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro σ _
        by_cases zero : σ=0 <;> simp [zero,freq,AddChar.map_add_eq_mul,mul_assoc]
      simp_rw [term]
      rw [← Finset.mul_sum,Finset.sum_comm,norm_mul,norm_inv,Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr pos.le)
      have split (σ : k) : (∑ x : Vec k N, if σ = 0 then (0:ℂ) else
          ψ (σ * eval (Fin.append x t) F + dot v x + dot w t)) =
          if σ=0 then 0 else rayTangentSum ψ F t σ 1 v w := by
        by_cases zero : σ=0 <;> simp [zero,rayTangentSum]
      simp_rw [split]
      cases active with
      | true =>
        simpa only [c,ite_true,one_mul,power,size] using
          Pencil.radicalSlice ψ nt odd P model t v w (live rfl t keep)
      | false =>
        apply (norm_sum_le ..).trans
        have terms (σ : k) : ‖if σ=0 then (0:ℂ) else rayTangentSum ψ F t σ 1 v w‖ ≤ q^power := by
          by_cases z : σ=0
          · simp only [z,ite_true,norm_zero];exact Real.rpow_nonneg pos.le _
          simp only [z,ite_false]
          simpa only [power,size] using rayTangent_norm_le ψ nt odd P model t (by simpa using z : σ*1≠0) v w
        apply (Finset.sum_le_sum fun σ _ ↦ terms σ).trans_eq
        simp [c,q,residueSize]
    · have off (x : Vec k N) : Fin.append x t ∉ endpoint O := fun h ↦ keep ((mem x t).mp h)
      simp only [centered,off,ite_false,zero_mul,Finset.sum_const_zero,norm_zero]
      exact mul_nonneg (inv_nonneg.mpr pos.le) (mul_nonneg (by cases active <;> simp [c,pos.le]) (Real.rpow_nonneg pos.le _))
  apply (Finset.sum_le_sum fun t _ ↦ each t).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Vec,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  change q^2*(q⁻¹*(c*q^power))=_
  cases active with
  | false =>
      change q^2*(q⁻¹*(q*q^power))=q^((N:ℝ)+2-r/2)
      rw [show (N:ℝ)+2-r/2=2+power by dsimp [power];ring,Real.rpow_add pos]
      norm_num
      field_simp [pos.ne']
      simp
  | true =>
      change q^2*(q⁻¹*(1*q^power))=q^((N:ℝ)+1-r/2)
      rw [show (N:ℝ)+1-r/2=1+power by dsimp [power];ring,Real.rpow_add pos,Real.rpow_one]
      field_simp [pos.ne']

end DimensionGrowth.MovingRadical
