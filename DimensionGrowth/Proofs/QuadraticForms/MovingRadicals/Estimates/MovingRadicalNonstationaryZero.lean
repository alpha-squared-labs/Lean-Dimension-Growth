/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalOrdinaryRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalZeroCentre
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightZeroCentre

/-! The nonstationary zero-centre contribution of the count for pencils with moving radicals, on an arbitrary
homogeneous endpoint mask. The tangential gradient is tested in the original
effective coordinates before solving for the nonzero scalar. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil.ZeroCentre MovingEightZeroCentre
variable {k : Type} [Field k] {N : ℕ}

@[expose] def zeroOn [Fintype k] (ψ : AddChar k ℂ) (F : Poly k (N+2)) (M : Vec k 2 → Prop)
    (h w : Vec k (N+2)) : ℂ :=
  scalarPiece ψ F {x | M (back (m:=N) (n:=2) x)}
    (fun h x b r ↦ b*r*(b+r)≠0 ∧ back (m:=N) (n:=2) (x+(r/(b+r)) • h)=0) h w

private def zeroRow (m : ℕ) : Fin 3 → ℝ × ℕ := ![(0,0),((m-2:ℕ),m-1),((m-1:ℕ),m)]

/-- All three zero-centre rows on the effective residue grid. The
largest term has amplitude q^(N-1) and frequency codimension N. -/
theorem nonstationaryZero_fitsFifth (m : ℕ) (size : 7≤m) : ∃ B : ℕ, ∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)] (F : Poly k (m+2)) (_hom : F.IsHomogeneous 3) (P : Pencil k m),
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (M : Vec k 2 → Prop), (∀ (c : k), c≠0 → ∀ t, M (c • t) ↔ M t) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    fitsFifth (n:=m+2) (fun z ↦ if front (m:=m) (n:=2) (gradientAt F (front z))=0 then 0 else
      zeroOn ψ F M (front z) (back z)) 2 B := by
  obtain ⟨b,flat⟩ := compatibleScaleSupports m (by omega)
  let d := max ((m+2)+(m+2)+2) b
  refine ⟨((m+2)+(m+2))+Fintype.card (Fin 3)*(((m+2)+(m+2))+d)+Fintype.card (Fin 3),?_⟩
  intro k _ _ _ _ F hom P model M radial ψ nt
  obtain ⟨U,S,cu,du,cs,ds,mid⟩ := flat k F hom
  let V : Fin 3 → Set (Vec (Alg k) ((m+2)+(m+2))) := ![Set.univ,U,S]
  have sets (i) : complexity (V i) d ∧ codimAtLeast (V i) (zeroRow m i).2 := by
    fin_cases i
    · let whole : Chart (Alg k) ((m+2)+(m+2)) := ⟨[],[]⟩
      refine ⟨⟨by dsimp [d]; omega,[whole],by simp [d],by simp [whole,Chart.bounded],by simp [V,whole,Chart.carrier]⟩,?_⟩
      exact Or.inr ⟨Nat.zero_le _,by simp [V,zeroRow,affineDim_univ]⟩
    · exact ⟨cu.enlarge (le_max_right ..),du⟩
    · exact ⟨cs.enlarge (le_max_right ..),ds⟩
  apply fitsFifth_of_finiteSupports (n:=m+2) (b:=d) (zeroRow m) V _ 2
    (fun i ↦ by
      have lo : (7:ℝ)≤m := by exact_mod_cast size
      fin_cases i <;> simp [zeroRow,Nat.cast_sub (show 2≤m by omega),Nat.cast_sub (show 1≤m by omega)] <;> linarith)
    (fun i ↦ by fin_cases i <;> simp [zeroRow] <;> omega)
    (fun i ↦ (sets i).1) (fun i ↦ (sets i).2)
  intro z
  let h := front (m:=m+2) (n:=m+2) z
  let w := back (m:=m+2) (n:=m+2) z
  have zw : Fin.append h w=z := Fin.append_castAdd_natAdd
  let D := front (m:=m) (n:=2) (gradientAt F h)
  let v := front (m:=m) (n:=2) w
  let q := residueSize k
  let A := univ.filter (fun u : k ↦ u≠0)
  have qp : 0≤q := Nat.cast_nonneg _
  let term := scaleTerm ψ F h w
  let G := if D=0 then (0:ℂ) else zeroOn ψ F M h w
  by_cases stat : D=0
  · refine ⟨0,Set.mem_univ _,?_⟩
    change ‖G‖≤2*q^(0:ℝ)
    simp [G,stat]
  have formula := zeroPieceOn_formula (by omega) ψ nt hom P model M radial h w
  change zeroOn ψ F M h w=(if M (back (m:=m) (n:=2) h) then (Fintype.card k:ℂ)^(m-2)*∑ u ∈ A,term u else 0) at formula
  have val : G=zeroOn ψ F M h w := ite_eq_right stat
  rw [←val] at formula
  by_cases reg : M (back (m:=m) (n:=2) h)
  swap
  · refine ⟨0,Set.mem_univ _,?_⟩
    change ‖G‖≤2*residueSize k^(0:ℝ)
    rw [formula,ite_eq_right reg,norm_zero]
    positivity
  rw [ite_eq_left reg] at formula
  have normG : ‖G‖=q^(m-2)*‖∑ u ∈ A,term u‖ := by rw [formula,norm_mul,norm_pow,Complex.norm_natCast]; rfl
  have isZero (u : k) (bad : v+u • D≠0) : term u=0 := ite_eq_right bad
  have active (u : k) (good : v+u • D=0) :
      ‖term u‖=‖punctured ψ (-(2*u*eval h F+dot w h)) 0 1‖ := by
    change ‖scaleTerm ψ F h w u‖=_
    rw [scaleTerm,ite_eq_left good,norm_mul,AddChar.norm_apply,one_mul]
  have termBound (u : k) : ‖term u‖≤q := by
    by_cases good : v+u • D=0
    · rw [active u good]; exact punctured_le .. 
    · rw [isZero u good,norm_zero]; exact qp
  have vanishRow (e : G=0) : ∃ i,geomGrid (V i) z ∧ ‖G‖≤2*q^(zeroRow m i).1 := by
    refine ⟨0,Set.mem_univ _,?_⟩
    simp [e,zeroRow]
  have nzD : D≠0 := stat
  by_cases one : ∃ u∈A,v+u • D=0
  swap
  · have vanish : ∑ u ∈ A,term u=0 := sum_eq_zero fun u hu ↦ isZero u (fun ok ↦ one ⟨u,hu,ok⟩)
    apply vanishRow
    exact norm_eq_zero.mp (by rw [normG,vanish,norm_zero,mul_zero])
  obtain ⟨u,hu,comp⟩ := one
  have sumEq : ∑ a ∈ A,term a=term u := sum_eq_single u
    (fun a _ ne ↦ isZero a (fun ok ↦ ne (smul_left_injective k nzD (add_left_cancel (ok.trans comp.symm)))))
    (fun no ↦ False.elim (no hu))
  rw [sumEq] at normG
  obtain ⟨compatible,flat⟩ := mid h w u comp
  rw [zw] at compatible flat
  by_cases flatRatio : 2*u*eval h F+dot w h=0
  · refine ⟨2,flat flatRatio,?_⟩
    change ‖G‖≤2*q^((m-1 : ℕ):ℝ)
    rw [normG,Real.rpow_natCast]
    calc
      _ ≤ q^(m-2)*q := mul_le_mul_of_nonneg_left (termBound u) (pow_nonneg qp _)
      _ = q^(m-1) := by rw [←pow_succ,show m-2+1=m-1 by omega]
      _ ≤ 2*q^(m-1) := by linarith [pow_nonneg qp (m-1)]
  refine ⟨1,compatible,?_⟩
  change ‖G‖≤2*q^((m-2 : ℕ):ℝ)
  rw [normG,active u comp,Real.rpow_natCast,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (punctured_nonzero ψ nt (neg_ne_zero.mpr flatRatio) 0 1) (pow_nonneg qp _)

end DimensionGrowth.MovingRadical
