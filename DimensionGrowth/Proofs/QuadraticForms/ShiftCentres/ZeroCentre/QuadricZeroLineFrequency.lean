/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLineRow
import Mathlib.LinearAlgebra.Matrix.Dual

/-! The two top-frequency equations on a rational zero line are
independent of all tangential frequency coordinates on p_y nonzero. -/

@[expose] public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] {N : ℕ}

def quadricZeroLineFrequency (g : Vec k 2) (h : Vec k (N+3)) :
    Vec k (N+3) →ₗ[k] Vec k N × (k × k) where
  toFun w := (front w, dot w (quadricZeroLineDirection N g),dot w h)
  map_add' w l := Prod.ext rfl (Prod.ext (add_dotProduct w l (quadricZeroLineDirection N g)) (add_dotProduct w l h))
  map_smul' s w := Prod.ext rfl (Prod.ext (smul_dotProduct s w (quadricZeroLineDirection N g)) (smul_dotProduct s w h))

private theorem zeroLine_dot_append (v d : Vec k N) (l p : Vec k 3) :
    dot (Fin.append v l) (Fin.append d p)=dot v d+dot l p := by
  simp [dot,Fin.sum_univ_add,-Fin.natAdd_eq_addNat]

/-- Given a complete tangential frequency and two normal twists, the
normal frequency can be chosen over the original field itself. -/
theorem quadricZeroLine_frequency_surjective (g : Vec k 2) (ng : g ≠ 0) (h : Vec k (N+3))
    (openY : (back (m:=N) h) 0 ≠ 0) : Function.Surjective (quadricZeroLineFrequency g h) := by
  let p : Vec k 3 := back h
  let d : Vec k N := front h
  rintro ⟨v,a,b⟩
  obtain ⟨i,unit⟩ := Function.ne_iff.mp ng
  change g i ≠ 0 at unit
  let t : Vec k 2 := Pi.single i (a/g i)
  have dotT : dot t g=a := by
    change (Pi.single i (a/g i)) ⬝ᵥ g=a
    simp [unit]
  obtain ⟨l,hit⟩ := (quadricZeroCentreTwistEquiv p openY).surjective (t,-(b-dot v d))
  have tail : Fin.tail l=t := congrArg Prod.fst hit
  have lp : dot l p=b-dot v d := neg_inj.mp (congrArg Prod.snd hit)
  have lg : dot l (flagTailLift g)=a := by
    have head : dot l (flagTailLift g)=l 0*0+dot (Fin.tail l) g := Fin.sum_univ_succ _
    rwa [head,mul_zero,zero_add,tail]
  refine ⟨Fin.append v l,Prod.ext (funext fun j ↦ Fin.append_left ..) (Prod.ext ?_ ?_)⟩
  · change dot (Fin.append v l) (Fin.append 0 (flagTailLift g))=a
    rw [zeroLine_dot_append,show dot v 0=0 from dotProduct_zero _,zero_add,lg]
  · change dot (Fin.append v l) h=b
    rw [←show Fin.append d p=h from Fin.append_castAdd_natAdd,zeroLine_dot_append,lp]
    abel

/-- A fixed common-zero displacement has a frequency fibre of dimension
at most two when the scalar varies. If the twists vanish for two
different scalars the frequency belongs to the one-dimensional kernel. -/
theorem quadricZeroLine_frequency_dimensions (g : Vec k 2) (ng : g ≠ 0) (h : Vec k (N+3))
    (openY : (back (m:=N) h) 0 ≠ 0) (u : Vec k N × (k × k)) :
    let J := quadricZeroLineFrequency g h
    finrank k J.ker=1 ∧ finrank k ((k ∙ u).comap J) ≤ 2 := by
  intro J
  let W := k ∙ u
  have onto := quadricZeroLine_frequency_surjective g ng h openY
  have dim : finrank k (Vec k N × (k × k))=N+2 := by
    simp [Module.finrank_prod]
  have rank := J.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,dim,finrank_fin_fun] at rank
  refine ⟨by omega,?_⟩
  have sur : Function.Surjective (W.mkQ.comp J) := W.mkQ_surjective.comp onto
  have r := (W.mkQ.comp J).finrank_range_add_finrank_ker
  have small : finrank k W ≤ 1 := by
    simpa [W] using (finrank_span_le_card (R:=k) ({u} : Set (Vec k N × (k × k))))
  have quotient := W.finrank_quotient_add_finrank
  rw [dim] at quotient
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,LinearMap.ker_comp,Submodule.ker_mkQ] at r
  change finrank k (W.comap J) ≤ 2
  omega

end DimensionGrowth
