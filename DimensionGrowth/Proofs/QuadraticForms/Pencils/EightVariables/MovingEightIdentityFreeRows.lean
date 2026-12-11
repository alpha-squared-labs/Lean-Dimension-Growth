/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightIdentityFreeSum
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightIdentitySupport
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointQuadraticBlock
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! Actual quadratic Gauss sums on the free-U regular identity branch. A
nonzero parameter form has at most q zeros. Off that line its punctured
ratio sum saves a square root over every finite residue field. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.MovingEightPair
variable {k : Type} [Field k]

theorem freeLinearValue_eq (P : Pencil k 2) (h : Vec k 8) (t : Vec k 2) :
    freeLinearValue P h t=dot (identityLinear P h) t := by
  simp [freeLinearValue,identityLinear,quad,Pencil.matrix,mulVec,dot,dotProduct,Fin.sum_univ_two]; ring

variable [Fintype k]

private theorem freeRatio_trivial (ψ : AddChar k ℂ) (σ L B : k) : ‖freeRatioSum ψ σ L B‖ ≤ residueSize k := by
  apply (norm_sum_le ..).trans
  simpa [AddChar.norm_apply,residueSize] using (show ((quadricZeroCentreRatios k).card : ℝ) ≤ Fintype.card k by
    exact_mod_cast Finset.card_le_univ (quadricZeroCentreRatios k))

/-- On the nonzero `L(T)` locus the complete ratio phase has nonzero
quadratic coefficient; deleting the two scalar endpoints costs at most two. -/
theorem freeRatio_gauss (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k ≠ 2)
    (σ L B : k) (ns : σ≠0) (nl : L≠0) : ‖freeRatioSum ψ σ L B‖ ≤ Real.sqrt (residueSize k)+2 := by
  let f (r : k) := ψ (σ*(r*(1-r))*L - r*B)
  have gauss := nonsingularScaledQuadratic_norm ψ nt odd (1 : Mat k 1) isSymm_one isUnit_one
    (-(σ*L)) (neg_ne_zero.mpr (mul_ne_zero ns nl)) (![σ*L-B] : Vec k 1)
  have full : ‖∑ r : k,f r‖ = Real.sqrt (residueSize k) := by
    rw [←(Equiv.funUnique (Fin 1) k).sum_comp f]
    convert gauss using 1
    · congr 1
      simp only [phaseSum,Set.mem_univ,ite_true]
      apply sum_congr rfl; intro x _
      apply congrArg ψ
      change σ*(x 0*(1-x 0))*L-x 0*B= -(σ*L)*quad 1 x+dot ![σ*L-B] x
      simp [quad,dot]; ring
    · norm_num [Real.sqrt_eq_rpow]
  let cut : Finset k := {0,1}
  have eqn : freeRatioSum ψ σ L B + ∑ r ∈ cut,f r = ∑ r : k,f r := by
    change (∑ r ∈ quadricZeroCentreRatios k,f r) + _ = _
    convert Finset.sum_sdiff (s₁:=cut) (s₂:=univ) (Finset.subset_univ cut) (f:=f) using 1
    simp [cut,quadricZeroCentreRatios,Finset.sdiff_eq_filter,not_or]
  have small : ‖∑ r ∈ cut,f r‖ ≤ 2 := by
    apply (norm_sum_le ..).trans
    simp [f,AddChar.norm_apply,cut]
  calc
    _ = ‖(∑ r : k,f r) - ∑ r ∈ cut,f r‖ := by rw [←eqn,add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le ..).trans (add_le_add full.le small)

theorem freePencil_gauss (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k ≠ 2)
    (P : Pencil k 2) (l : Vec k 8) (σ : k) (t : Vec k 2) (ns : σ≠0) (unit : (P.matrix t).det ≠ 0) :
    ‖freePencilSum ψ P l σ t‖ = residueSize k := by
  let v : Vec k 2 := ![σ*eval t (P.b 0)+l 6,σ*eval t (P.b 1)+l 7]
  let c := σ*eval t P.C + l 3*t 0 + l 4*t 1
  have phase (z : Vec k 2) : σ*remainder P (freeSource t z)+dot l (Fin.append (0:Vec k 3) (freeSource t z)) =
      (σ*quad (P.matrix t) z+dot v z)+c := by
    have normalEq : normal (freeSource t z)=t := by funext i; fin_cases i <;> rfl
    have zEq : (![z 0,z 1] : Vec k 2)=z := by funext i; fin_cases i <;> rfl
    rw [dot_append (s:=3) (b:=5),show dot (front (n:=5) l) 0=0 from dotProduct_zero _,zero_add]
    simp only [remainder,normalEq]
    simp [freeSource,dot,Fin.sum_univ_succ,back,v,c,zEq]; ring
  simp_rw [freePencilSum,phase,AddChar.map_add_eq_mul,←Finset.sum_mul,norm_mul,AddChar.norm_apply,mul_one]
  have gauss := nonsingularScaledQuadratic_norm ψ nt odd (P.matrix t) ((P.sym₀.smul _).add (P.sym₁.smul _))
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr unit)) σ ns v
  simpa [phaseSum,AddChar.map_add_eq_mul] using gauss

variable [NeZero (2:k)] [NeZero (3:k)]

/-- The free identity sum has the `(5,6)` and `(9/2,4)` bounds. These
estimates include every original ratio, pencil coordinate and scalar. -/
theorem identity_free_rows {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2) (H : Poly k 2)
    (hH : H.IsHomogeneous 2) (nH : H≠0) (model : ∀ (a : Vec k 3) (y : Vec k 5),
      eval (Fin.append a y) F = dot a (output 0 H y)+remainder P y)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k ≠ 2) (h l : Vec k 8)
    (p₀ : h 3=0) (p₁ : h 4=0) (v₀ : l 0=0) (v₁ : l 1=0) (nw : h 5≠0) :
    ‖identitySum ψ F P H h l‖ ≤ residueSize k^5 ∧
    (identityLinear P h≠0 → ‖identitySum ψ F P H h l‖ ≤ 4*residueSize k^(9/2 : ℝ)) := by
  classical
  let q := residueSize k
  have pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  let a := identityLinear P h
  let term (t : Vec k 2) := if (eval t H≠0 ∧ (P.matrix t).det≠0) ∧ l 2≠0 then
    freeRatioSum ψ (freeSigma H l t) (freeLinearValue P h t) (dot l h) * freePencilSum ψ P l (freeSigma H l t) t else 0
  have size (t) : ‖term t‖ ≤ q^2 ∧ (dot a t≠0 → ‖term t‖ ≤ (Real.sqrt q+2)*q) := by
    dsimp only [term]
    split_ifs with ok
    swap
    · simp only [norm_zero]; exact ⟨sq_nonneg _,fun _ ↦ by positivity⟩
    have nz : freeSigma H l t≠0 := div_ne_zero (neg_ne_zero.mpr ok.2) ok.1.1
    rw [norm_mul,freePencil_gauss ψ nt odd P l _ t nz ok.1.2]
    exact ⟨(mul_le_mul_of_nonneg_right (freeRatio_trivial ..) pos.le).trans_eq (by ring),fun nt0 ↦
      mul_le_mul_of_nonneg_right (freeRatio_gauss ψ nt odd _ _ _ nz ((freeLinearValue_eq P h t) ▸ nt0)) pos.le⟩
  rw [identitySum_free_eq hom P H hH nH model ψ h l p₀ p₁ v₀ v₁ nw,norm_mul,Complex.norm_natCast]
  change q*‖∑ t,term t‖ ≤ _ ∧ (_ → q*‖∑ t,term t‖ ≤ _)
  have total : (Fintype.card (Vec k 2):ℝ)=q^2 := by simp [Vec,q,residueSize]
  constructor
  · have cap := (norm_sum_le univ term).trans (sum_le_sum fun t _ ↦ (size t).1)
    simp only [sum_const,card_univ,nsmul_eq_mul,total] at cap
    exact (mul_le_mul_of_nonneg_left cap pos.le).trans_eq (by ring)
  intro active
  let line := univ.filter (fun t : Vec k 2 ↦ dot a t=0)
  have proper : linForm a ≠ 0 := by
    intro van; apply active; funext i
    have atI := congrArg (eval (Pi.single i (1:k))) van
    fin_cases i <;> simpa [linForm,Pi.single_apply,a] using atI
  have lineBound : (line.card:ℝ) ≤ q := by
    have lin : (linForm a).IsHomogeneous 1 :=
      (homogeneousSubmodule (Fin 2) k 1).sum_mem fun i _ ↦ (isHomogeneous_X k i).C_mul _
    have deg := lin.totalDegree_le
    have bound := finiteFieldPolynomial_zeroCard (n:=1) (linForm a) proper
    have cast : line.card = Set.ncard {t | eval t (linForm a)=0} := by
      rw [←Set.ncard_coe_finset]; congr 1; ext t; simp [line,linForm,dot]
    have count : line.card ≤ Fintype.card k := by
      rw [cast]; simp only [pow_one] at bound
      exact bound.trans ((Nat.mul_le_mul_right (Fintype.card k) deg).trans_eq (one_mul _))
    change (line.card:ℝ) ≤ (Fintype.card k:ℝ)
    exact_mod_cast count
  have sumTerm (t) : ‖term t‖ ≤ (Real.sqrt q+2)*q + (if dot a t=0 then q^2 else 0) := by
    by_cases hit : dot a t=0
    · rw [ite_eq_left hit]; exact (size t).1.trans (le_add_of_nonneg_left (by positivity))
    · rw [ite_eq_right hit,add_zero]; exact (size t).2 hit
  have cap : ‖∑ t,term t‖ ≤ ∑ t : Vec k 2, ((Real.sqrt q+2)*q + (if dot a t=0 then q^2 else 0)) :=
    (norm_sum_le ..).trans (sum_le_sum fun t _ ↦ sumTerm t)
  have lineSum : (∑ t : Vec k 2, if dot a t=0 then q^2 else 0)= (line.card:ℝ)*q^2 := by
    rw [←sum_filter]; simp [line]
  rw [sum_add_distrib,lineSum] at cap
  simp only [sum_const,card_univ,nsmul_eq_mul,total] at cap
  have root := Real.one_le_sqrt.mpr one
  have powEq : q^(9/2:ℝ)=q^4*Real.sqrt q := by rw [show (9/2:ℝ)=4+1/2 by norm_num,Real.rpow_add pos,Real.rpow_ofNat,Real.sqrt_eq_rpow]
  change q*‖∑ t,term t‖ ≤ 4*q^(9/2:ℝ)
  rw [powEq]
  calc
    _ ≤ q*(q^2*((Real.sqrt q+2)*q)+q*q^2) := by
      apply mul_le_mul_of_nonneg_left (cap.trans _) pos.le
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right lineBound (sq_nonneg _))
    _ ≤ _ := by nlinarith [mul_nonneg (show 0≤q^4 by positivity) (sub_nonneg.mpr root)]

end DimensionGrowth.MovingEightPair
