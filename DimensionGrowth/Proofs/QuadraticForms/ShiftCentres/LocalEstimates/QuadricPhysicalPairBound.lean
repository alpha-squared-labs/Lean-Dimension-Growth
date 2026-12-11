/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalMask
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularCentreRadical
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres

/-! The projected physical Fourier estimate needs only a uniform bound
on a fixed original scalar pair. The cardinality of the actual compatible
normal fibre supplies this bound even with degenerate tangent matrix. -/

public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open Pencil
variable {k : Type} [Field k] [Fintype k] {N : ℕ}

theorem quadricPhysicalPair_fibreBound (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (C : Vec k 3 → k)
    (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (d v : Vec k N) (p l : Vec k 3) (s : Vec k 2) :
    let good := Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p (s 0) (s 1)∈M.mulVecLin.range
    ‖quadricPhysicalPair F ψ (Fin.append d p) (Fin.append v l) s‖ ≤
      good.card*residueSize k^((N:ℝ)-M.rank/2) := by
  intro good
  classical
  let keep (t : Vec k 3) := t 0≠0 ∧ (t+p) 0≠0 ∧ quadricCentreCoefficient t p (s 0) (s 1)≠0
  let term (t : Vec k 3) := if keep t
    then ∑ x : Vec k N,ψ (quadricCentrePhase M B C d v t p l (s 0) (s 1) x) else 0
  let U := residueSize k^((N:ℝ)-M.rank/2)
  have nu : 0≤U := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases den : s 0*s 1*(s 0+s 1)≠0
  swap
  · rw [quadricPhysicalPair,ite_eq_right den,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) nu
  have value : quadricPhysicalPair F ψ (Fin.append d p) (Fin.append v l) s=∑ t,term t := by
    rw [quadricPhysicalPair,ite_eq_left den]
    unfold phaseSum
    rw [←(Fin.appendEquiv (α:=k) N 3).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
    apply sum_congr rfl
    intro t _
    have add (x : Vec k N) : Fin.append x t+Fin.append d p=Fin.append (x+d) (t+p) := by
      funext i;cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
    have tail (x : Vec k N) (a : Vec k 3) : back (Fin.append x a)=a := funext fun i ↦ Fin.append_right ..
    have dual (x : Vec k N) : dot (Fin.append v l) (Fin.append x t)=dot v x+dot l t := by
      simp [dot,Fin.sum_univ_add,-Fin.natAdd_eq_addNat]
    have append (x : Vec k N) : (Fin.appendEquiv (α:=k) N 3) (x,t)=Fin.append x t := rfl
    simp only [append,Set.mem_ofPred_eq,add,tail,model,dual,term,keep,quadricCentrePhase]
    split_ifs with yes
    · apply sum_congr rfl;intro x _;congr 1;ring
    · simp
  rw [value]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ t : Vec k 3,if t∈good then U else 0 := by
      apply sum_le_sum
      intro t _
      by_cases yes : keep t
      · obtain ⟨off,on⟩ := quadricRegularCentre_tangentSum ψ nt odd M sym B C d v t p l (s 0) (s 1) yes.2.2
        by_cases h : quadricCentreFrequency M B d v t p (s 0) (s 1)∈M.mulVecLin.range
        · simp only [term,yes,ite_true,good,Finset.mem_filter,Finset.mem_univ,true_and,h,on h,U,le_refl]
        · simp only [term,yes,ite_true,good,Finset.mem_filter,Finset.mem_univ,true_and,h,ite_false,off h,norm_zero,le_refl]
      · rw [show term t=0 from ite_eq_right yes,norm_zero];split_ifs <;> positivity
    _ = _ := by simp [U]

theorem quadricPhysical_regularAverage (F : Poly k (N+3)) (ψ : AddChar k ℂ) (h w : Vec k (N+3)) :
    scalarPlaneAverage (quadricPhysicalPair F ψ h w)=quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0}
      ψ (front h) (front w) (back h) (back w) := by
  unfold scalarPlaneAverage quadricRegularCentreScalarPiece scalarPiece
  rw [show Fin.append (front (m:=N) h) (back h)=h from Fin.append_castAdd_natAdd,
    show Fin.append (front (m:=N) w) (back w)=w from Fin.append_castAdd_natAdd,←(finTwoArrowEquiv k).symm.sum_comp,Fintype.sum_prod_type]
  apply congrArg _
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun r _ ↦ ?_
  by_cases yes : b*r*(b+r)≠0
  · simp [quadricPhysicalPair,finTwoArrowEquiv,yes,phaseSum,appendMask,and_assoc]
  · simp [quadricPhysicalPair,finTwoArrowEquiv,yes,phaseSum]

theorem quadricTen_regular_of_pairBound (projection : Claim.projectScalarStrata) (K : ℝ) (nn : 0≤K) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
    ∀ (F : Poly k (7+3)),F.IsHomogeneous 3 → ∀ (ψ : AddChar k ℂ), ψ≠1 →
      (∀ (h w : Vec k (7+3)) (a : Vec k 2),‖quadricPhysicalPair F ψ h w a‖≤K*residueSize k^(6:ℝ)) →
      fitsFifth (fun z : Vec k (10+10) ↦ quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ
        (front (n:=3) (front (n:=10) z)) (front (n:=3) (back (m:=10) z)) (back (m:=7) (front (n:=10) z)) (back (m:=7) (back (m:=10) z))) A b := by
  obtain ⟨b,p,A,high⟩ := quadricPhysicalPair_highSupport 7 12 (by decide) (by decide)
  let C := max K (A:ℝ)
  have nc : 0≤C := nn.trans (le_max_left ..)
  obtain ⟨R,d,nr,project⟩ := scalarPlaneAverage_fitsFifth projection 10 b 2 (by decide) (11/2) 6 C nc
    (by norm_num) (by norm_num)
  refine ⟨R,d,p,nr,?_⟩
  intro k _ _ char F hom ψ nt bound
  obtain ⟨S,cx,cod,off⟩ := high k char F hom ψ nt
  let T (z : Vec k (10+10)) := quadricPhysicalPair F ψ (front (n:=10) z) (back (m:=10) z)
  have each (z a) : ‖T z a‖≤C*residueSize k^(6:ℝ) :=
    (bound _ _ a).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have one : 1≤residueSize k := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have rows := project k S T cx cod (fun z ↦ average_norm_le _ _ ((sum_le_sum
    (fun a _ ↦ each z a)).trans_eq (by simp [Vec,residueSize]))) (fun z a ↦ (each z a).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by norm_num : (6:ℝ)≤11/2+1)) nc))
    (fun z a miss ↦ (off z a miss).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  simpa only [T,quadricPhysical_regularAverage] using rows

end DimensionGrowth
