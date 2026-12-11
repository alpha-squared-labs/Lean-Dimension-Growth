/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalCutFamily
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalMask
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalPairBound

/-! Tangential orthogonality removes every point outside the moving
radical quadric while preserving the actual fixed-scalar transform. -/
public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.RegularRadicalCut
open MaskedRay
variable {k : Type} [Field k] {N : ℕ} [Fintype k] [NeZero (2:k)]

private theorem trace (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (C : Vec k 3 → k)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (d v : Vec k N) (p l : Vec k 3) (s : Vec k 2) (good : s 0*s 1*(s 0+s 1)≠0)
    (c : M.mulVecLin.ker) (freq : c.val ⬝ᵥ v=0) (shift : eval p (quadricRadicalOutputMap M B c)=0) :
    let h := Fin.append d p
    let w := Fin.append v l
    extensionSum (family F (quadricRadicalOutputMap M B c)).family (Algebra.ofId k (Alg k)) ψ (Fin.append (Fin.append s h) w)=
      quadricPhysicalPair F ψ h w s := by
  intro h w
  let Q := quadricRadicalOutputMap M B c
  let σ := s 0+s 1
  have ns : σ≠0 := right_ne_zero_of_mul good
  have qh := quadricRadicalOutput_homogeneous M B bh Q ⟨c,rfl⟩
  have vanish (t : Vec k 3) (hit : quadricCentreFrequency M B d v t p (s 0) (s 1)∈M.mulVecLin.range) :
      eval (σ • t+s 1 • p) Q=0 := by
    have comp := quadricRegularRadical_compatibility M sym B bh d v p t (s 0) (s 1) ns hit c
    simp only [freq,shift,zero_add,mul_zero,add_zero] at comp
    have mid : eval (t+(s 1/σ) • p) Q=0 := (mul_eq_zero.mp comp).resolve_left ns
    have eq : σ • (t+(s 1/σ) • p)=σ • t+s 1 • p := by rw [smul_add,smul_smul,show σ*(s 1/σ)=s 1 by field_simp]
    rw [←eq,qh.eval_smul,mid,mul_zero]
  have out (x : Vec k (N+3)) : (fun i ↦ eval (Fin.append (Fin.append s h) x) ((family F Q).outputs i))=x := by
    ext i;simp [family,physical,MaskedRay.physicalTwists,xVar,-Fin.natAdd_eq_addNat]
  have tail (x : Vec k N) (a : Vec k 3) : back (Fin.append x a)=a := funext fun i ↦ Fin.append_right ..
  have add (x : Vec k N) (t : Vec k 3) : Fin.append x t+h=Fin.append (x+d) (t+p) := by
    funext i;cases i using Fin.addCases <;> simp [h,-Fin.natAdd_eq_addNat]
  have dual (x : Vec k N) (t : Vec k 3) : dot w (Fin.append x t)=dot v x+dot l t := by
    change (∑ i : Fin (N+3),Fin.append v l i*Fin.append x t i)=_
    rw [Fin.sum_univ_add]
    simp [dot,-Fin.natAdd_eq_addNat]
  change extensionSum (family F Q).family _ ψ _=quadricPhysicalPair F ψ h w s
  rw [polynomialTwists_trace _ rfl,quadricPhysicalPair,ite_eq_left good]
  unfold phaseSum
  simp only [Set.mem_ofPred_eq,grid,out,
    show ∀ x,eval (Fin.append (Fin.append s h) x) (family F Q).phase=_ from fun x ↦ physicalPhase_eval F s h x]
  have rearrange (G : Vec k (N+3) → ℂ) : ∑ x,G x=∑ t : Vec k 3,∑ x : Vec k N,G (Fin.append x t) := by
    rw [←(Fin.appendEquiv (α:=k) N 3).sum_comp G,Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  conv_lhs => rw [rearrange]
  conv_rhs => rw [rearrange]
  apply sum_congr rfl
  intro t _
  simp only [add,tail,show back (m:=N) h=p from tail ..,model,dual]
  by_cases live : t 0≠0 ∧ (t+p) 0≠0 ∧ quadricCentreCoefficient t p (s 0) (s 1)≠0
  swap
  · simp only [live,and_false,ite_false,sum_const_zero]
  by_cases keep : eval (σ • t+s 1 • p) Q=0
  · simp only [σ] at keep
    simp only [keep,true_and]
    apply sum_congr rfl
    intro x _
    rw [ite_eq_left (And.intro ns live),ite_eq_left live]
  · have absent : quadricCentreFrequency M B d v t p (s 0) (s 1)∉M.mulVecLin.range := fun hit ↦ keep (vanish t hit)
    have dead := (quadricRegularCentre_tangentSum ψ nt odd M sym B C d v t p l (s 0) (s 1) live.2.2).1 absent
    simp only [σ] at keep
    simp only [keep,false_and,ite_false,sum_const_zero]
    rw [←dead]
    apply sum_congr rfl
    intro x _
    rw [ite_eq_left live]
    dsimp only [quadricCentrePhase]
    exact congrArg ψ (by ring)

end DimensionGrowth.RegularRadicalCut
