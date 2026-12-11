/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightFreeRaySupport
import Mathlib.Tactic

/-! Assemble the free-scale estimates on the nonzero adapted ray. The
small row outside the free-U locus uses the same argument for both ranks. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.MovingEightFreeRay
open MovingEightSingularDirection MovingEightPair
variable {k : Type} [Field k] [Fintype k]

private theorem noTransverse (ψ : AddChar k ℂ) (rad : Bool) (F : Poly k 8) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (hH : H.IsHomogeneous 2) (free : ray rad P b H=0)
    (h l : Vec k 8) (u : k) (flat : h 4=0) : fixed ψ rad F P b H h l u=0 := by
  have atQ : eval ![1,0] H=0 := congrFun free 1
  have value (v : k) : eval ![v,0] H=0 := by
    have vec : (![v,0] : Vec k 2)=v • ![1,0] := by funext i; fin_cases i <;> simp
    rw [vec,hH.eval_smul,atQ,mul_zero]
  simp [fixed,endpoints,flat,value]

theorem off_joint [NeZero (2:k)] [NeZero (3:k)] {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (hb : ∀ i,(b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (model : ∀ a y, eval (Fin.append a y) F=dot a (output b H y)+remainder P y)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (rad : Bool) (row : rad=true → ∀ j,P.M₀ 1 j=0)
    (free : ray rad P b H=0) (h l : Vec k 8) (L : ℝ) (cap : ∀ u, ‖fixed ψ rad F P b H h l u‖ ≤ L)
    (out : Fin.append h l ∉ joint rad P b H) : ‖raySlicedSum ψ F P b H h l‖ ≤ L := by
  rw [ray_eq_sum hom P b H hb hH model ψ nt odd rad row]
  let f := fixed ψ rad F P b H h l
  by_cases live : ∃ u, f u ≠ 0
  swap
  · push Not at live
    change ‖∑ u, f u‖ ≤ L
    simp [live,(norm_nonneg _).trans (cap 0)]
  obtain ⟨u,nu⟩ := live
  have transverse : h 4 ≠ 0 := fun flat ↦ nu (noTransverse ψ rad F P b H hH free h l u flat)
  have eligible (v : k) (nv : f v ≠ 0) : project rad l+v • displacement rad P b H h=0 := by
    by_contra fail
    exact nv (fixed_off ψ rad F P b H h l v free (Or.inr fail))
  have z (v : k) (nv : f v ≠ 0) : project rad l+v • displacement rad P b H h+(0:k) • (0 : Vec k 3)=0 := by simp [eligible v nv]
  have only (v : k) (_ : v∈univ) (other : v≠u) : f v=0 := by
    by_contra nv
    obtain ⟨⟨a,aa⟩,c,cc⟩ := twoScalars other (z v nv) (z u nu)
    have frontEq : front (n:=8) (Fin.append h l)=h := funext (Fin.append_left h l)
    have backEq : back (m:=8) (Fin.append h l)=l := funext (Fin.append_right h l)
    exact out (by simp only [joint,Set.mem_ofPred_eq,frontEq,backEq]; exact ⟨transverse,by simpa using aa,by simpa using cc⟩)
  change ‖∑ v, f v‖ ≤ L
  rw [sum_eq_single u only (fun no ↦ False.elim (no (mem_univ u)))]
  exact cap u

private def radicalInverse (P : Pencil k 2) : Mat k 2 := diagonal ![(P.M₀ 0 0)⁻¹,0]

omit [Fintype k] in
private theorem radicalLift (P : Pencil k 2) (first : P.M₀ 0 0≠0) (row : ∀ j, P.M₀ 1 j=0)
    (v : Vec k 2) (nv : v 1=0) : P.M₀ *ᵥ (radicalInverse P *ᵥ v)=v := by
  have col := P.sym₀.apply (1 : Fin 2) 0
  funext i; fin_cases i <;> simp [radicalInverse,mulVec,dotProduct,Fin.sum_univ_two,diagonal_apply,row,col,nv,first]

theorem fixed_rankOne (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (F : Poly k 8) (P : Pencil k 2) (rank : P.M₀.rank=1) (row : ∀ j, P.M₀ 1 j=0)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (hH : H.IsHomogeneous 2)
    (h l : Vec k 8) (u : k) (free : ray true P b H=0) : ‖fixed ψ true F P b H h l u‖ ≤ 17*residueSize k^4 := by
  by_cases off : u=0 ∨ project true l+u • displacement true P b H h≠0
  · rw [fixed_off ψ true F P b H h l u free off,norm_zero]; positivity
  push Not at off
  have first : P.M₀ 0 0 ≠ 0 := by
    intro zero
    have mat : P.M₀=0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> first | exact zero | exact row _ | exact (P.sym₀.apply 1 0).trans (row _)
    simp [mat] at rank
  have v : linearTwist P b H h l u 1=0 := congrFun off.2 2
  have p : pencilTwist P 1=0 := congrFun free 2
  have cap := fixed_bound ψ nt odd true (radicalInverse P) (isSymm_diagonal _) F P b H hH h l u off.1 free off.2
    (radicalLift P first row _ v) (radicalLift P first row _ p) (Or.inr (by simp [rank]))
  let q := residueSize k
  have qp : 0<q := by dsimp [q,residueSize]; positivity
  have q1 : 1≤q := by dsimp [q,residueSize]; exact_mod_cast Fintype.card_pos (α:=k)
  have sq : 1≤Real.sqrt q := Real.one_le_sqrt.mpr q1
  have pack : q*q^(2-(1:ℝ)/2)*(q*(17*Real.sqrt q))=17*q^4 := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ = 17 * (q^(2:ℕ) * (q^(2-(1:ℝ)/2)*q^((1:ℝ)/2))) := by ring
      _ = _ := by rw [←Real.rpow_add qp,←Real.rpow_natCast,←Real.rpow_add qp]; norm_num
  rw [rank,Nat.cast_one] at cap
  refine cap.trans (le_trans ?_ pack.le)
  change q*q^(2-(1:ℝ)/2)*(q*(14+3*Real.sqrt q)) ≤ _
  gcongr
  linarith

/-- Rank-one rows (4,0) and (5,6). The set in the second conclusion has
geometric codimension six by `joint_rankOne_codim`. -/
theorem rankOne_rows [NeZero (2:k)] [NeZero (3:k)] {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (P : Pencil k 2) (rank : P.M₀.rank=1) (row : ∀ j,P.M₀ 1 j=0)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (hb : ∀ i,(b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (model : ∀ a y, eval (Fin.append a y) F=dot a (output b H y)+remainder P y)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (free : ray true P b H=0) (h l : Vec k 8) :
    ‖raySlicedSum ψ F P b H h l‖ ≤ 17*residueSize k^5 ∧
      (Fin.append h l ∉ joint true P b H → ‖raySlicedSum ψ F P b H h l‖ ≤ 17*residueSize k^4) := by
  have cap (u : k) := fixed_rankOne ψ nt odd F P rank row b H hH h l u free
  refine ⟨?_,off_joint hom P b H hb hH model ψ nt odd true (fun _ ↦ row) free h l _ cap⟩
  rw [ray_eq_sum hom P b H hb hH model ψ nt odd true (fun _ ↦ row)]
  exact (norm_sum_le ..).trans ((sum_le_sum fun u _ ↦ cap u).trans_eq (by simp [residueSize]; ring))

/-- Rank-two rows (4,0), (9/2,4), and (5,6) for the original ray. -/
theorem rankTwo_joint_rows [NeZero (2:k)] [NeZero (3:k)] {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (P : Pencil k 2) (nd : P.M₀.det≠0) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i,(b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (model : ∀ a y, eval (Fin.append a y) F=dot a (output b H y)+remainder P y)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (free : ray false P b H=0) (h l : Vec k 8) :
    let S := raySlicedSum ψ F P b H h l
    ‖S‖ ≤ residueSize k^5 ∧
      (Fin.append h l ∉ joint false P b H → ‖S‖ ≤ residueSize k^4) ∧
      (Fin.append h l ∉ deep P.M₀⁻¹ P b H → ‖S‖ ≤ residueSize k^4*(16+3*Real.sqrt (residueSize k))) := by
  intro S
  have bound := rankTwo_rows hom P nd b H hb hH model ψ nt odd free h l
  have small := off_joint hom P b H hb hH model ψ nt odd false (by simp) free h l _ (fun u ↦ (fixed_rankTwo ψ nt odd F P nd b H hH h l u free).1)
  refine ⟨bound.1,small,?_⟩
  intro outside
  by_cases on : Fin.append h l∈joint false P b H
  · apply bound.2
    intro flat
    have eq : back (m:=8) (Fin.append h l)=l := funext (Fin.append_right h l)
    exact outside ⟨on,eq ▸ flat⟩
  · exact (small on).trans (le_mul_of_one_le_right (by positivity) (by linarith [Real.sqrt_nonneg (residueSize k)]))

end DimensionGrowth.MovingEightFreeRay
