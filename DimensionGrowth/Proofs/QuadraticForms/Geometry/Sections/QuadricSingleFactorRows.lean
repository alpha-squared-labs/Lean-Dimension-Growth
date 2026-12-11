/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularFactorRows
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitMarkedRows

/-! The complete nonopposite table on the complement of the original
hyperplane and one descended extra factor of the radical outputs. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricRegularFactor

theorem single_factor_nonopposite :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3<Fintype.card k →
      ∀ (F : Poly k (7+3)), F.IsHomogeneous 3 → effective F=10 →
      ∀ (M : Mat k 7), M.IsSymm → M.rank=4 → ∀ (B : Fin 7 → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (l : Dual k (Vec k 3)) (L : Vec k 7 →ₗ[k] Vec k 3), (∃ z : Vec k 2, l (flagTailLift z)≠0) →
      (∀ x,L (M *ᵥ x)=0) → (∀ t,L (quadricZeroCentreOutputs B t)=l t • t) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 →
      let U := {t : Vec k 3 | t 0≠0 ∧ l t≠0}
      fitsFifth (fun z : Vec k (10+10) ↦ scalarPiece ψ F {y | back (m:=7) y∈U}
        (fun _ _ u r ↦ u*r*(u+r)≠0) (front z) (back z)) 10 b := by
  classical
  obtain ⟨a,zero⟩ := zeroCentre_marked_rows
  obtain ⟨b,regular⟩ := fitsFifth_of_marked_factor
  refine ⟨a+b,?_⟩
  intro k _ _ _ size F cub full M sym rk B bh C model l L off kill out ψ nt U
  have rank := rank_on_section B bh l off L out
  have base (z : Vec k 2) (van : ∀ i,eval z (quadricZeroCentreRestriction B i)=0) :
      l (flagTailLift z)=0 := by
    let t := flagTailLift z
    have none : quadricZeroCentreOutputs B t=0 := funext fun i ↦ by
      change eval (flagTailLift z) (B i)=0
      rw [←eval_linearPullback]; exact van i
    have eq := out t
    rw [none,map_zero,eq_comm,smul_eq_zero] at eq
    change l t=0
    exact eq.elim id (fun h ↦ by rw [h,map_zero])
  have ztable := zero k size F cub full M sym B bh rank C model l l (fun z van ↦ ⟨base z van,base z van⟩) ψ nt
  simp only [and_self] at ztable
  obtain ⟨z,zoff⟩ := off
  have nl : l≠0 := fun e ↦ zoff (DFunLike.congr_fun e _)
  have odd : ringChar k≠2 := fun eq ↦ NeZero.ne (2:k)
    (by simpa using (ringChar.spec k 2).2 (by rw [eq]))
  have rtable := regular k F M sym rk B L l nl kill out C model U (fun _ on ↦ on.2) ψ nt odd
  have sum := fitsFifth_add (by norm_num : (0:ℝ)≤7) (by norm_num : (0:ℝ)≤3) ztable rtable
  rw [show (7:ℝ)+3=10 by norm_num] at sum
  apply sum.of_norm_le
  intro x
  let h : Vec k (7+3) := front x
  let w : Vec k (7+3) := back x
  have join := quadricCentre_original_partition F U ψ (front h) (front w) (back h) (back w)
  rw [show Fin.append (front (m:=7) h) (back (m:=7) h)=h from Fin.append_castAdd_natAdd,
    show Fin.append (front (m:=7) w) (back (m:=7) w)=w from Fin.append_castAdd_natAdd] at join
  exact le_of_eq (congrArg norm join)

/-- If the common factor is proportional to the normal coordinate, the regular
centre avoids its plane automatically. The zero centre uses the full positive
binary-output estimate, including binary rank one. -/
theorem normal_factor_nonopposite (gauss : Claim.quadraticAndScalarSums) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3<Fintype.card k →
      ∀ (F : Poly k (7+3)), F.IsHomogeneous 3 → effective F=10 →
      ∀ (M : Mat k 7), M.IsSymm → M.rank=4 → ∀ (B : Fin 7 → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (l : Dual k (Vec k 3)) (L : Vec k 7 →ₗ[k] Vec k 3), l≠0 → (∀ t,l t=0 ↔ t 0=0) →
      (∀ x,L (M *ᵥ x)=0) → (∀ t,L (quadricZeroCentreOutputs B t)=l t • t) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 →
      let U := {t : Vec k 3 | t 0≠0 ∧ l t≠0}
      fitsFifth (fun z : Vec k (10+10) ↦ scalarPiece ψ F {y | back (m:=7) y∈U}
        (fun _ _ u r ↦ u*r*(u+r)≠0) (front z) (back z)) 35 b := by
  classical
  obtain ⟨a,zero⟩ := quadricZeroCentre_original_rankInput_rows 7 (by decide)
  obtain ⟨b,regular⟩ := fitsFifth_of_marked_factor
  refine ⟨a+b,?_⟩
  intro k _ _ _ size F cub full M sym rk B bh pos C model l L nl same kill out ψ nt U
  let H := {t : Vec k 3 | t 0≠0}
  have mask : U=H := by ext t;exact ⟨And.left,fun hy ↦ ⟨hy,(same t).not.mpr hy⟩⟩
  have odd : ringChar k≠2 := fun eq ↦ NeZero.ne (2:k)
    (by simpa using (ringChar.spec k 2).2 (by rw [eq]))
  have ztable := zero k size F cub full M sym B bh pos (Or.inr gauss) C model ψ nt
  have rtable := regular k F M sym rk B L l nl kill out C model H (fun t on ↦ (same t).not.mpr on) ψ nt odd
  have sum := fitsFifth_add (by norm_num : (0:ℝ)≤32) (by norm_num : (0:ℝ)≤3) ztable rtable
  rw [show (32:ℝ)+3=35 by norm_num] at sum
  rw [mask]
  apply sum.of_norm_le
  intro z
  let h : Vec k (7+3) := front z
  let w : Vec k (7+3) := back z
  let p : Vec k 3 := back h
  let Z := quadricZeroCentreScalarPieceOn F (fun _ ↦ True) H ψ (front h) (front w) p (back w)
  let R := quadricRegularCentreScalarPiece F H ψ (front h) (front w) p (back w)
  change ‖scalarPiece ψ F {y | back y∈H} _ h w‖≤‖(if p 0=0 then 0 else Z)+R‖
  have part := quadricCentre_original_partition F H ψ (front h) (front w) p (back w)
  rw [show Fin.append (front (m:=7) h) p=h from Fin.append_castAdd_natAdd,
    show Fin.append (front (m:=7) w) (back (m:=7) w)=w from Fin.append_castAdd_natAdd] at part
  rw [part]
  by_cases hp : p 0=0
  · have empty : Z=0 := quadricZeroCentre_standard_noNormalShift F ψ _ _ _ _ hp
    change ‖Z+R‖≤‖(if p 0=0 then 0 else Z)+R‖
    rw [ite_eq_left hp,empty]
  · rw [ite_eq_right hp]

end DimensionGrowth.QuadricRegularFactor
