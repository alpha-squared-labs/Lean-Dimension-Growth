/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilZeroCentreTransform
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilZeroCentreStationary
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightZeroCentre

/-! The zero-barycentre rows for regular pencils in the count for large regular binary pencils on
the original shifts and frequencies. All supports are chosen before the additive character. -/
public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.Pencil.ZeroCentre
open MovingEightZeroCentre

@[expose] def zeroRow (m : ℕ) : Fin 4 → ℝ × ℕ := ![(0,0),((m-2:ℕ),m-1),((m-1:ℕ),m),(m,2*m)]

theorem zeroPiece_supportRows (m : ℕ) (size : 7≤m) : ∃ B : ℕ, ∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)] (F : Poly k (m+2)) (_hom : F.IsHomogeneous 3) (P : Pencil k m),
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∃ V : Fin 4 → Set (Vec (Alg k) ((m+2)+(m+2))),
      (∀ i,complexity (V i) B ∧ codimAtLeast (V i) (zeroRow m i).2) ∧
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ z : Vec k ((m+2)+(m+2)), ∃ i,geomGrid (V i) z ∧
        ‖zeroPiece ψ F P (front (m:=m+2) (n:=m+2) z) (back (m:=m+2) (n:=m+2) z)‖ ≤ 2*residueSize k^(zeroRow m i).1 := by
  obtain ⟨b,flat⟩ := compatibleScaleSupports m (by omega)
  obtain ⟨c,stationary⟩ := stationarySupport m (by omega)
  let d := max ((m+2)+(m+2)+2) (max b c)
  refine ⟨d,?_⟩
  intro k _ _ _ _ F hom P model
  obtain ⟨U,S,cu,du,cs,ds,mid⟩ := flat k F hom
  obtain ⟨T,ct,dt,deep⟩ := stationary k P
  let V : Fin 4 → Set (Vec (Alg k) ((m+2)+(m+2))) := ![Set.univ,U,S,T]
  refine ⟨V,?_,?_⟩
  · intro i
    fin_cases i
    · let whole : Chart (Alg k) ((m+2)+(m+2)) := ⟨[],[]⟩
      refine ⟨⟨by dsimp [d]; omega,[whole],by simp [d],by simp [whole,Chart.bounded],by simp [V,whole,Chart.carrier]⟩,?_⟩
      exact Or.inr ⟨Nat.zero_le _,by simp [V,zeroRow,affineDim_univ]⟩
    · exact ⟨cu.enlarge (by dsimp [d]; omega),du⟩
    · exact ⟨cs.enlarge (by dsimp [d]; omega),ds⟩
    · exact ⟨ct.enlarge (by dsimp [d]; omega),dt⟩
  intro ψ nt z
  let h := front (m:=m+2) (n:=m+2) z
  let w := back (m:=m+2) (n:=m+2) z
  have zw : Fin.append h w=z := Fin.append_castAdd_natAdd
  let D := front (m:=m) (n:=2) (gradientAt F h)
  let v := front (m:=m) (n:=2) w
  let q := residueSize k
  let A := univ.filter (fun u : k ↦ u≠0)
  have qp : 0≤q := Nat.cast_nonneg _
  let term := scaleTerm ψ F h w
  let G := zeroPiece ψ F P h w
  have formula := zeroPiece_formula (by omega) ψ nt hom P model h w
  change G=(if regularMember P (back (m:=m) (n:=2) h) then (Fintype.card k:ℂ)^(m-2)*∑ u ∈ A,term u else 0) at formula
  by_cases reg : regularMember P (back (m:=m) (n:=2) h)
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
  by_cases free : D=0 ∧ v=0
  · have uniqueShift := tangentGradient P hom model h
    have hit := deep (front (m:=m) (n:=2) h) v (back (m:=m) (n:=2) h) (back (m:=m) (n:=2) w) reg free.2 (uniqueShift ▸ free.1)
    have hf : Fin.append (front (m:=m) (n:=2) h) (back (m:=m) (n:=2) h)=h := Fin.append_castAdd_natAdd
    have wf : Fin.append v (back (m:=m) (n:=2) w)=w := Fin.append_castAdd_natAdd
    rw [hf,wf,zw] at hit
    have count : (A.card:ℝ)≤q := by
      change (A.card:ℝ) ≤ (Fintype.card k:ℝ)
      exact_mod_cast A.card_le_univ
    have sumb : ‖∑ u ∈ A,term u‖≤q*q := (norm_sum_le ..).trans
      ((sum_le_sum (fun u _ ↦ termBound u)).trans (by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right count qp))
    refine ⟨3,hit,?_⟩
    change ‖G‖≤2*q^(m:ℝ)
    rw [normG,Real.rpow_natCast]
    calc
      _ ≤ q^(m-2)*(q*q) := mul_le_mul_of_nonneg_left sumb (pow_nonneg qp _)
      _ = q^m := by rw [←sq,←pow_add,show m-2+2=m by omega]
      _ ≤ 2*q^m := by linarith [pow_nonneg qp m]
  by_cases one : ∃ u∈A,v+u • D=0
  swap
  · have vanish : ∑ u ∈ A,term u=0 := sum_eq_zero fun u hu ↦ isZero u (fun ok ↦ one ⟨u,hu,ok⟩)
    apply vanishRow
    exact norm_eq_zero.mp (by rw [normG,vanish,norm_zero,mul_zero])
  obtain ⟨u,hu,comp⟩ := one
  have nzD : D≠0 := fun eq ↦ free ⟨eq,by simpa [eq] using comp⟩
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

/-- The zero-centre part satisfies the fifth-scale budget with amplitude
constant two, uniformly in the field, the pencil and the character. -/
theorem zeroPiece_fitsFifth (m : ℕ) (size : 7≤m) : ∃ B : ℕ, ∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)] (F : Poly k (m+2)) (_hom : F.IsHomogeneous 3) (P : Pencil k m),
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    fitsFifth (n:=m+2) (fun z ↦ zeroPiece ψ F P (front (m:=m+2) (n:=m+2) z) (back (m:=m+2) (n:=m+2) z)) 2 B := by
  obtain ⟨d,rows⟩ := zeroPiece_supportRows m size
  refine ⟨((m+2)+(m+2))+Fintype.card (Fin 4)*(((m+2)+(m+2))+d)+Fintype.card (Fin 4),?_⟩
  intro k _ _ _ _ F hom P model
  obtain ⟨V,support,bounds⟩ := rows k F hom P model
  intro ψ nt
  exact fitsFifth_of_finiteSupports (n:=m+2) (b:=d) (zeroRow m) V _ 2
    (fun i ↦ by
      have realSize : (7:ℝ)≤m := by exact_mod_cast size
      fin_cases i <;> simp [zeroRow,Nat.cast_sub (show 2≤m by omega),Nat.cast_sub (show 1≤m by omega)] <;> linarith)
    (fun i ↦ by fin_cases i <;> simp [zeroRow] <;> omega)
    (fun i ↦ (support i).1) (fun i ↦ (support i).2) (bounds ψ nt)

end DimensionGrowth.Pencil.ZeroCentre
