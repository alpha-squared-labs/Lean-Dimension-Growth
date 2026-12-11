/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalOddPlane
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalPhysicalRows
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayFrequencySupport
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres

/-! The finite-direction and single-scalar rows in width seven at odd
rank five. At width eight, rank seven, the masked ray estimate already
bounds the full scalar pair at the required physical Fourier degree. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay

theorem offAndSingleFiveRows (E : ℕ) :
    ∃ b C p : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p<ringChar k →
    ∀ (P : Pencil k 7) (I : Fin 5 ↪ Fin 7) (F : Poly k 9),F.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (d : ℕ) (D : Poly k 2) (pos : 0<d),d≤E → ∀ (form : D.IsHomogeneous d),D≠0 →
    let M := EndpointOpen.ofForm D form pos
    (∀ t,M.test t → (P.matrix t).rank=5 ∧ ((P.matrix t).submatrix I I).det≠0) →
    (∀ t,M.test t → eta P t=0) → finrank k (curveFrequencySpace P M.test)≤3 →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
      (∀ T∈([offCurveTerm P F ψ M.test M,singleCurveTerm P F ψ M.test M] : List _),
       fitsFifth (fun z ↦ if front (n:=9) z=0 then 0 else scalarPlaneAverage (T z)) C b) := by
  obtain ⟨A,p₁,na,pair⟩ := oddMaskedPairBounds 7 E
  obtain ⟨b,C,p₂,physical⟩ := selectedPhysicalRows 7 E 10 (by decide) (by decide) (8*A) (by positivity) (by norm_num) (by norm_num)
  have all (i : Fin 7) := rayFrequencySupport 7 i (by omega)
  choose c chartV using all
  let B := univ.sup c
  let b₁ := 18+Fintype.card Bool*(18+max (18+1) B)+Fintype.card Bool
  let C' := max C ⌈2*A⌉₊
  refine ⟨max b b₁,C',max p₁ p₂,?_⟩
  intro k _ _ _ _ large P I F hom model d D pos cap form nz M chart van dim ψ nt T which
  have bound (z a) := pair k (by omega) 5 (by decide) P I F hom model d D pos cap form chart van ψ nt z a
  let U := offCurveTerm P F ψ M.test M
  let V := singleCurveTerm P F ψ M.test M
  let Q := residueSize k
  have one : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have qp := zero_le_one.trans one
  rcases List.mem_cons.mp which with rfl|tail
  · have out := physical k (by omega) F hom d D pos cap form nz ψ nt U (fun z a live ↦ by
      by_cases miss : pairFrequency F (front z) (back z) a∉curveFrequencySpace P M.test
      · exact ite_eq_left miss
      · exact (live (ite_eq_right miss)).elim) (fun z a ↦ by
      by_cases miss : pairFrequency F (front z) (back z) a∉curveFrequencySpace P M.test
      · rw [show U z a=_ from ite_eq_left miss]
        have est := (bound z a).2 miss
        norm_num only [Nat.cast_ofNat,show (7:ℝ)-5/2+1/2=5 by norm_num] at est
        convert est using 1;norm_num;ring
      · rw [show U z a=0 from ite_eq_right miss,norm_zero];exact mul_nonneg (by positivity) (Real.rpow_nonneg qp _))
    exact (out.monoConstant (by exact_mod_cast (le_max_left C ⌈2*A⌉₊))).enlarge (le_max_left ..)
  have eq : T=V := by simpa [V] using tail
  subst T
  let W := curveFrequencySpace P M.test
  let i : Fin 7 := ⟨finrank k W,by change finrank k W≤3 at dim;omega⟩
  obtain ⟨S,cx,cod,land⟩ := chartV i k F hom W rfl
  let j := 7-(i.val+1)
  have cost : 6*(5:ℝ)-j≤5*(7:ℝ)-6 := by
    have num : 3≤j := by dsimp [i,j];change finrank k W≤3 at dim;omega
    have jr : (3:ℝ)≤j := by exact_mod_cast num
    linarith
  have row := supportedFifthRows 7 B j (by decide) 5 (2*A) (by positivity) cost (by dsimp [j];omega) S
    (cx.enlarge (le_sup (f:=c) (mem_univ i))) cod (fun z ↦ if front (n:=9) z=0 then 0 else scalarPlaneAverage (V z))
    (fun z ↦ by
      by_cases zero : front (n:=9) z=0
      · rw [ite_eq_left zero,norm_zero];exact mul_nonneg (by positivity) (Real.rpow_nonneg qp _)
      rw [ite_eq_right zero]
      apply singleCurve_average _ _ _ _ _ _ _ (mul_nonneg (by positivity) (Real.rpow_nonneg qp _))
      intro a _
      have est := (bound z a).1
      norm_num only [Nat.cast_ofNat,show (7:ℝ)-5/2+1/2=5 by norm_num] at est
      apply est.trans
      change (Q+1)*(A*Q^(5:ℝ))≤Q*(2*A*Q^(5:ℝ))
      exact (mul_le_mul_of_nonneg_right (by linarith : Q+1≤2*Q) (mul_nonneg na (Real.rpow_nonneg qp _))).trans_eq (by ring))
    (fun z live ↦ by
      have any : ∃ a,V z a≠0 := by
        by_contra! none;apply live;simp [scalarPlaneAverage,none]
      obtain ⟨a,ha⟩ := any
      have test := (singleCurveTerm_live P F ψ M.test M z a ha).2.2
      simpa only [show Fin.append (front (n:=9) z) (back (m:=9) z)=z from Fin.append_castAdd_natAdd] using
        land (front z) (back z) (pairScale a) test)
  exact (row.monoConstant ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right C ⌈2*A⌉₊)))).enlarge (le_max_right b b₁)

theorem freeEightSevenRows (E : ℕ) :
    ∃ b C p : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p<ringChar k →
    ∀ (P : Pencil k 8) (I : Fin 7 ↪ Fin 8) (F : Poly k 10),F.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (d : ℕ) (D : Poly k 2) (pos : 0<d),d≤E → ∀ (form : D.IsHomogeneous d),D≠0 →
    let M := EndpointOpen.ofForm D form pos
    (∀ t,M.test t → (P.matrix t).rank=7 ∧ ((P.matrix t).submatrix I I).det≠0) →
    (∀ t,M.test t → eta P t=0) → ∀ (ψ : AddChar k ℂ),ψ≠1 →
      fitsFifth (fun z ↦ if front (n:=10) z=0 then 0 else scalarPlaneAverage (freeCurveTerm P F ψ M.test M z)) C b := by
  obtain ⟨A,p₁,na,pair⟩ := oddMaskedPairBounds 8 E
  obtain ⟨b,C,p₂,physical⟩ := selectedPhysicalRows 8 E 12 (by decide) (by decide) (2*A) (by positivity) (by norm_num) (by norm_num)
  refine ⟨b,C,max p₁ p₂,?_⟩
  intro k _ _ _ _ large P I F hom model d D pos cap form nz M chart van ψ nt
  let Q := residueSize k
  have one : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have qp := zero_le_one.trans one
  apply physical k (by omega) F hom d D pos cap form nz ψ nt
  · intro z a live;unfold freeCurveTerm at live ⊢;split_ifs with h
    · rfl
    · exact (live (ite_eq_right h)).elim
  intro z a
  unfold freeCurveTerm
  split_ifs with keep
  swap
  · rw [norm_zero];exact mul_nonneg (by positivity) (Real.rpow_nonneg qp _)
  have est := (pair k (by omega) 7 (by decide) P I F hom model d D pos cap form chart van ψ nt z a).1
  norm_num only [Nat.cast_ofNat,show (8:ℝ)-7/2+1/2=5 by norm_num] at est
  apply est.trans
  change (Q+1)*(A*Q^(5:ℝ))≤2*A*Q^((12:ℝ)/2)
  rw [show (12:ℝ)/2=5+1 by norm_num,Real.rpow_add (zero_lt_one.trans_le one),Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right (by linarith : Q+1≤2*Q) (mul_nonneg na (Real.rpow_nonneg qp _))).trans_eq (by ring)

end DimensionGrowth.MovingRadical
