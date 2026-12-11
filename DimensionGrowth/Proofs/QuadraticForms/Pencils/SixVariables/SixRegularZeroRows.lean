/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularZeroScalar
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularZeroShift
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularZeroSupport
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightZeroCentre

/-! The zero-barycentre rows of the six-variable regular-pencil count on the original eight shifts
and eight frequencies. Both exceptional sets are chosen before the additive
character. -/
public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.SixRegular.ZeroCentre
open SixRegularPencil MovingEightZeroCentre

@[expose] def zeroRow : Fin 3 → ℝ × ℕ := ![(4,0),(5,6),(6,12)]

theorem zeroPiece_supportRows : ∃ B : ℕ, ∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)] (F : Poly k 8) (_hom : F.IsHomogeneous 3) (P : Pencil k 6),
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∃ V : Fin 3 → Set (Vec (Alg k) 16),
      (∀ i,complexity (V i) B ∧ codimAtLeast (V i) (zeroRow i).2) ∧
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ z : Vec k 16, ∃ i,geomGrid (V i) z ∧
        ‖zeroPiece ψ F P (front (m:=8) (n:=8) z) (back (m:=8) (n:=8) z)‖ ≤ 2*residueSize k^(zeroRow i).1 := by
  obtain ⟨b,flat⟩ := flatSupport
  obtain ⟨c,stationary⟩ := stationarySupport
  let d := max 18 (max b c)
  refine ⟨d,?_⟩
  intro k _ _ _ _ F hom P model
  obtain ⟨S,cs,ds,mid⟩ := flat k F hom
  obtain ⟨T,ct,dt,deep⟩ := stationary k P
  let V : Fin 3 → Set (Vec (Alg k) 16) := ![Set.univ,S,T]
  refine ⟨V,?_,?_⟩
  · intro i
    fin_cases i
    · let whole : Chart (Alg k) 16 := ⟨[],[]⟩
      refine ⟨⟨by dsimp [d]; omega,[whole],by simp [d],by simp [whole,Chart.bounded],by simp [V,whole,Chart.carrier]⟩,?_⟩
      exact Or.inr ⟨by decide,by simp [V,zeroRow,affineDim_univ]⟩
    · exact ⟨cs.enlarge (by dsimp [d]; omega),ds⟩
    · exact ⟨ct.enlarge (by dsimp [d]; omega),dt⟩
  intro ψ nt z
  let h := front (m:=8) (n:=8) z
  let w := back (m:=8) (n:=8) z
  have zw : Fin.append h w=z := Fin.append_castAdd_natAdd
  let D := front (m:=6) (n:=2) (gradientAt F h)
  let v := front (m:=6) (n:=2) w
  let q := residueSize k
  let A := univ.filter (fun u : k ↦ u≠0)
  have qp : 0≤q := Nat.cast_nonneg _
  let term := scaleTerm ψ F h w
  let G := zeroPiece ψ F P h w
  have formula := zeroPiece_formula ψ nt hom P model h w
  change G=(if regularAt P (back (m:=6) (n:=2) h) then (Fintype.card k:ℂ)^4*∑ u ∈ A,term u else 0) at formula
  by_cases reg : regularAt P (back (m:=6) (n:=2) h)
  swap
  · refine ⟨0,Set.mem_univ _,?_⟩
    change ‖G‖≤2*residueSize k^(4:ℝ)
    rw [formula,ite_eq_right reg,norm_zero]
    positivity
  rw [ite_eq_left reg] at formula
  have normG : ‖G‖=q^4*‖∑ u ∈ A,term u‖ := by rw [formula,norm_mul,norm_pow,Complex.norm_natCast]; rfl
  have isZero (u : k) (bad : v+u • D≠0) : term u=0 := ite_eq_right bad
  have active (u : k) (good : v+u • D=0) :
      ‖term u‖=‖punctured ψ (-(2*u*eval h F+dot w h)) 0 1‖ := by
    change ‖scaleTerm ψ F h w u‖=_
    rw [scaleTerm,ite_eq_left good,norm_mul,AddChar.norm_apply,one_mul]
  have termBound (u : k) : ‖term u‖≤q := by
    by_cases good : v+u • D=0
    · rw [active u good]; exact punctured_le .. 
    · rw [isZero u good,norm_zero]; exact qp
  have generic (e : ‖G‖≤2*q^4) : ∃ i, geomGrid (V i) z ∧ ‖G‖≤2*q^(zeroRow i).1 := by
    exact ⟨0,Set.mem_univ _,by simpa [zeroRow] using e⟩
  by_cases free : D=0 ∧ v=0
  · have uniqueShift := tangentGradient P hom model h
    have hit := deep (front (m:=6) (n:=2) h) v (back (m:=6) (n:=2) h) (back (m:=6) (n:=2) w) reg free.2 (uniqueShift ▸ free.1)
    have hf : Fin.append (front (m:=6) (n:=2) h) (back (m:=6) (n:=2) h)=h := Fin.append_castAdd_natAdd
    have wf : Fin.append v (back (m:=6) (n:=2) w)=w := Fin.append_castAdd_natAdd
    rw [hf,wf,zw] at hit
    have count : (A.card:ℝ)≤q := by
      change (A.card:ℝ) ≤ (Fintype.card k:ℝ)
      exact_mod_cast A.card_le_univ
    have sumb : ‖∑ u ∈ A,term u‖≤q*q := (norm_sum_le ..).trans
      ((sum_le_sum (fun u _ ↦ termBound u)).trans (by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right count qp))
    refine ⟨2,hit,?_⟩
    change ‖G‖≤2*q^(6:ℝ)
    rw [normG,Real.rpow_ofNat]
    calc
      _ ≤ q^4*(q*q) := mul_le_mul_of_nonneg_left sumb (pow_nonneg qp _)
      _ ≤ 2*q^6 := by nlinarith [pow_nonneg qp 6]
  by_cases one : ∃ u∈A,v+u • D=0
  swap
  · have vanish : ∑ u ∈ A,term u=0 := sum_eq_zero fun u hu ↦ isZero u (fun ok ↦ one ⟨u,hu,ok⟩)
    apply generic
    rw [normG,vanish,norm_zero,mul_zero]
    positivity
  obtain ⟨u,hu,comp⟩ := one
  have nzD : D≠0 := fun eq ↦ free ⟨eq,by simpa [eq] using comp⟩
  have sumEq : ∑ a ∈ A,term a=term u := sum_eq_single u
    (fun a _ ne ↦ isZero a (fun ok ↦ ne (smul_left_injective k nzD (add_left_cancel (ok.trans comp.symm)))))
    (fun no ↦ False.elim (no hu))
  rw [sumEq] at normG
  by_cases flatRatio : 2*u*eval h F+dot w h=0
  · have hit := mid h w u comp flatRatio
    rw [zw] at hit
    refine ⟨1,hit,?_⟩
    change ‖G‖≤2*q^(5:ℝ)
    rw [normG,Real.rpow_ofNat]
    calc
      _ ≤ q^4*q := mul_le_mul_of_nonneg_left (termBound u) (pow_nonneg qp _)
      _ ≤ 2*q^5 := by nlinarith [pow_nonneg qp 5]
  apply generic
  rw [normG,active u comp,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (punctured_nonzero ψ nt (neg_ne_zero.mpr flatRatio) 0 1) (pow_nonneg qp _)

/-- The zero-centre part satisfies the fifth-scale budget with amplitude
constant two, uniformly in the field, the pencil and the character. -/
theorem zeroPiece_fitsFifth : ∃ B : ℕ, ∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)] (F : Poly k 8) (_hom : F.IsHomogeneous 3) (P : Pencil k 6),
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    fitsFifth (n:=8) (fun z ↦ zeroPiece ψ F P (front (m:=8) (n:=8) z) (back (m:=8) (n:=8) z)) 2 B := by
  obtain ⟨d,rows⟩ := zeroPiece_supportRows
  refine ⟨16+Fintype.card (Fin 3)*(16+d)+Fintype.card (Fin 3),?_⟩
  intro k _ _ _ _ F hom P model
  obtain ⟨V,support,bounds⟩ := rows k F hom P model
  intro ψ nt
  exact fitsFifth_of_finiteSupports (n:=8) (b:=d) zeroRow V _ 2
    (fun i ↦ by fin_cases i <;> norm_num [zeroRow]) (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ (support i).1) (fun i ↦ (support i).2) (bounds ψ nt)

end DimensionGrowth.SixRegular.ZeroCentre
