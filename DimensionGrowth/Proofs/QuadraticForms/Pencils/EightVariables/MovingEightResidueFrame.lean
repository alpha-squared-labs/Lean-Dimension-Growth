/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightNonopposite
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeOriginal
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightCompatibleShear
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.Algebra.CharP.CharAndCard

/-! Convert a moving presentation over the residue field into the rational
quotient and the normalized equation used by the local Fourier estimates. -/
public noncomputable section
open MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth.MovingEightPair
open MovingEightOpposite (grouped Source)

theorem normalized_residue_quotient {k : Type} [Field k] [Fintype k] {n : ℕ} {F : Poly k n}
    (char : 3<ringChar k) (hom : F.IsHomogeneous 3) (moving : movingEight F) :
    ∃ (L : Vec k n →ₗ[k] Vec k 8) (G : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2),
      Function.Surjective L ∧ F=linearPullback L G ∧ G.IsHomogeneous 3 ∧ P.regular ∧ P.minRank 1 ∧
      (∀ i, (b i).IsHomogeneous 2) ∧ H.IsHomogeneous 2 ∧ H≠0 ∧
      (∀ a y,eval (Fin.append a y) G=dot a (output b H y)+remainder P y) ∧
      (b=0 ∨ ¬∃ v,compatibleBinary b H v) := by
  obtain ⟨P,b,H,hb,hH,nz,reg,nonzero,R,onto,values⟩ := moving
  have size : (3:Cardinal)≤Cardinal.mk k := by
    rw [Cardinal.mk_fintype]
    exact_mod_cast char.le.trans (Nat.le_of_dvd Fintype.card_pos
      ((ringChar.spec k (Fintype.card k)).mp (Nat.cast_card_eq_zero k)))
  have rank : P.minRank 1 := by
    intro t hit
    obtain ⟨i,j,entry⟩ : ∃ i j,(P.matrix t) i j≠0 := by
      by_contra! van
      exact nonzero t hit (Matrix.ext van)
    let p : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ i,fun _ _ _ ↦ Subsingleton.elim ..⟩
    let q : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ j,fun _ _ _ ↦ Subsingleton.elim ..⟩
    exact (flagFrame_rank_iff_minor _ 1).mpr ⟨p,q,by rw [Matrix.det_fin_one]; exact entry⟩
  have sur : Function.Surjective (grouped (k:=k)) := by
    rintro ⟨⟨t,x⟩,⟨⟨a,w⟩,c⟩⟩
    refine ⟨![a 0,a 1,c,t 0,t 1,w,x 0,x 1],?_⟩
    ext i <;> first | fin_cases i <;> rfl | rfl
  have dim : finrank k (Vec k 8)=finrank k (Source k) := by simp [Source,finrank_prod]
  let e := LinearEquiv.ofBijective (grouped (k:=k)) ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur,sur⟩
  let L := e.symm.toLinearMap.comp R
  have surL : Function.Surjective L := e.symm.surjective.comp onto
  obtain ⟨J,sec⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surL)
  have read (v) : R (J v)=grouped v := by
    change R (J v)=e v
    exact e.symm.injective ((LinearMap.congr_fun sec v).trans (e.symm_apply_apply v).symm)
  let G := linearPullback J F
  have gh : G.IsHomogeneous 3 := homogeneous_linearPullback J hom
  have eq : F=linearPullback L G := by
    apply hom.funext_of_le_card (homogeneous_linearPullback L gh) _ size
    intro x
    rw [eval_linearPullback,show eval (L x) G=eval (J (L x)) F from eval_linearPullback ..,values,values,read]
    have inv : grouped (L x)=R x := e.apply_symm_apply _
    rw [inv]
  have form (a : Vec k 3) (y : Vec k 5) :
      eval (Fin.append a y) G=dot a (output b H y)+remainder P y := by
    rw [show eval (Fin.append a y) G=eval (J (Fin.append a y)) F from eval_linearPullback ..,values,read]
    have coords : Fin.append a y=![a 0,a 1,a 2,y 0,y 1,y 2,y 3,y 4] := by
      funext i
      cases i using Fin.addCases (m:=3) (n:=5) with
      | left i => rw [Fin.append_left]; fin_cases i <;> rfl
      | right i => rw [Fin.append_right]; fin_cases i <;> rfl
    rw [coords]
    simp [grouped,output,normal,remainder,dot,Fin.sum_univ_three,Fin.sum_univ_two]
    ring
  by_cases compatibility : ∃ v,compatibleBinary b H v
  swap
  · exact ⟨L,G,P,b,H,surL,eq,gh,reg,rank,hb,hH,nz,form,Or.inr compatibility⟩
  obtain ⟨v,hv⟩ := compatibility
  obtain ⟨j,_,sheared⟩ := compatibleBinary_normalize P b H v hb hH hv form
  let T := compatibleShear v j
  let Q := T.toLinearMap.comp L
  let G' := linearPullback T.symm.toLinearMap G
  have hom' : G'.IsHomogeneous 3 := homogeneous_linearPullback _ gh
  refine ⟨Q,G',P,0,H,T.surjective.comp surL,?_,hom',reg,rank,fun _ ↦ isHomogeneous_zero ..,hH,nz,?_,Or.inl rfl⟩
  · apply hom.funext_of_le_card (homogeneous_linearPullback Q hom') _ size
    intro x
    calc eval x F = eval (L x) G := eq ▸ eval_linearPullback ..
         _ = eval (T.symm (T (L x))) G := by rw [T.symm_apply_apply]
         _ = eval (Q x) G' := (eval_linearPullback ..).symm
         _ = eval x (linearPullback Q G') := (eval_linearPullback ..).symm
  · exact fun a y ↦ (eval_linearPullback ..).trans (sheared a y)

end DimensionGrowth.MovingEightPair
