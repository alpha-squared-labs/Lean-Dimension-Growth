/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

import all DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSecondMoment
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
public import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFiniteSums

/-! The original ternary ratio sum at a rational projective singular point.
Averaging translations in its direction imposes a single polar equation on
the original ternary grid and preserves all oscillation on that surface. -/

public noncomputable section
open scoped Classical
open MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]

/-- For each fixed ratio, additive translation in the singular direction
cuts out the exact quadratic level on which the original sum is supported. -/
theorem cubicRatio_singularDirectionProjection {n : ℕ} (P : Poly k n) (hom : P.IsHomogeneous 3)
    (v : Vec k n) (sing : v ∈ singularCone P) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (t : k) (l : Vec k n) :
    (∑ x : Vec k n, ψ (t*eval x P+dot l x)) =
    ∑ x : Vec k n with t*eval x (polar P v)+dot l v = 0, ψ (t*eval x P+dot l x) := by
  classical
  let w (x : Vec k n) := ψ (t*eval x P + dot l x)
  let d (x : Vec k n) := t * eval x (polar P v) + dot l v
  have shift (x : Vec k n) (a : k) : w (x+a • v) = w x*ψ (a*d x) := by
    have singularPolar (y : Vec k n) : eval v (polar P y) = 0 := by
      simp [polar,smul_eq_C_mul,sing.2]
    have linear : eval x (polar P (a • v)) = a * eval x (polar P v) := by
      simp [polar,smul_eq_C_mul,Finset.mul_sum,mul_assoc]
    have trans := cubic_add_polars hom x (a • v)
    rw [hom.eval_smul,sing.1,mul_zero,add_zero,(cubicPolar_homogeneous hom x).eval_smul,
      singularPolar,mul_zero,add_zero,linear] at trans
    have df : dot l (x+a • v) = dot l x+a*dot l v := by
      change l ⬝ᵥ (x+a • v) = _
      rw [dotProduct_add,dotProduct_smul,smul_eq_mul]; rfl
    change ψ _ = ψ _*ψ _
    rw [←ψ.map_add_eq_mul,trans,df]
    dsimp [d]
    ring_nf
  have fixed (a : k) : ∑ x : Vec k n, w (x+a • v) = ∑ x, w x := Equiv.sum_comp (Equiv.addRight (a • v)) w
  let q : ℂ := Fintype.card k
  have nz : q ≠ 0 := by dsimp [q]; norm_num
  have orth (s : k) : ∑ a : k, ψ (a*s) = if s=0 then q else 0 := by
    simpa only [q,Nat.cast_ite,Nat.cast_zero] using AddChar.sum_mulShift s (AddChar.IsPrimitive.of_ne_one nt)
  change (∑ x, w x) = ∑ x with d x=0, w x
  apply mul_left_cancel₀ nz
  calc
    _ = ∑ a : k, ∑ x, w (x+a • v) := by simp [fixed,q,nsmul_eq_mul]
    _ = ∑ x, w x * (if d x=0 then q else 0) := by
      rw [Finset.sum_comm]
      simp_rw [shift,←Finset.mul_sum,orth]
    _ = _ := by
      rw [Finset.mul_sum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases zero : d x=0 <;> simp [zero,mul_comm]

private theorem cubicRatio_projectedBound (P : Poly k 3) (hom : P.IsHomogeneous 3) (eff : effective P=3)
    (v : Vec k 3) (live : v≠0) (sing : v ∈ singularCone P) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (t : k) (ht : t≠0) (l : Vec k 3) : ‖∑ x, ψ (t*eval x P+dot l x)‖ ≤ 2*residueSize k^2 := by
  let Q := polar P v
  have lin : LinearIndependent k (fun i ↦ pderiv i P) := linearIndependent_iff_card_eq_finrank_span.mpr
    (by simpa only [Fintype.card_fin,Set.finrank,effective] using eff.symm)
  have nz : Q≠0 := by
    intro zero
    apply live
    apply lin.fintypeLinearCombination_injective
    rw [map_zero]
    exact zero
  have hQ : Q.totalDegree=2 := (cubicPolar_homogeneous hom v).totalDegree nz
  let a := -(dot l v)/t
  let R := Q-C a
  have rne : R≠0 := by
    intro e
    rw [sub_eq_zero.mp e,totalDegree_C] at hQ
    contradiction
  have dR : R.totalDegree ≤ 2 := (totalDegree_sub_C_le Q a).trans hQ.le
  let S := Finset.univ.filter fun x : Vec k 3 ↦ t*eval x Q+dot l v=0
  have points : (S : Set _) = {x : Vec k 3 | eval x R=0} := by
    ext x
    simp only [S,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_ofPred_eq,R,map_sub,eval_C,
      sub_eq_zero,a,eq_div_iff ht]
    constructor <;> intro eq <;> linear_combination eq
  have count : S.card ≤ 2 * Fintype.card k^2 := by
    rw [←Set.ncard_coe_finset,points]
    exact (finiteFieldPolynomial_zeroCard (n:=2) R rne).trans (Nat.mul_le_mul_right _ dR)
  rw [cubicRatio_singularDirectionProjection P hom v sing ψ nt t l]
  change ‖∑ x ∈ S, ψ (t*eval x P+dot l x)‖ ≤ _
  calc
    _ ≤ (S.card:ℝ) := (norm_sum_le ..).trans_eq (by simp)
    _ ≤ _ := by unfold residueSize; exact_mod_cast count

omit [NeZero (2:k)] [NeZero (3:k)] in
private theorem ternaryRatioTrace (P : Poly k 3) (U : k) (ψ : AddChar k ℂ) (z : Vec k 4) :
    extensionSum (ratioPhase P U) (Algebra.ofId k (Alg k)) ψ z =
      ∑ r ∈ quadricZeroCentreRatios k, (∑ x : Vec k 3, ψ ((U/(r*(1-r)))*eval x P + dot (Fin.init z) x))*
          ψ (-(z (Fin.last 3)*r)) := by
  classical
  let l := Fin.init z
  let κ := z (Fin.last 3)
  let V := quadricZeroCentreRatios k
  let t (r : k) := U/(r*(1-r))
  have split : Fin.snoc l κ = z := Fin.snoc_init_self z
  change _ = ∑ r ∈ V, (∑ x : Vec k 3, ψ (t r*eval x P+dot l x))*ψ (-(κ*r))
  conv_lhs => rw [←split,cubicRatioTrace]
  have char : extendChar (E:=k) ψ = ψ := by ext a; simp [extendChar]
  simp only [char,Algebra.algebraMap_self,MvPolynomial.map_id,singleFT,ratioCoefficientSum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro x _
  simp only [←ψ.map_add_eq_mul]
  congr 1
  change t r*eval x P-κ*r+dot l x = _
  ring

/-- The pointwise `Claim.cubicRatio` trace estimate for every essential homogeneous
ternary cubic with a rational projective singularity. The character,
the original frequency and the split type of the cubic are arbitrary. -/
theorem cubicRatio_rationalSingularPointwise (P : Poly k 3) (hom : P.IsHomogeneous 3)
    (eff : effective P = 3) (singular : ∃ v : Vec k 3, v ≠ 0 ∧ v ∈ singularCone P)
    (U : k) (hu : U ≠ 0) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (z : Vec k 4) :
    ‖extensionSum (ratioPhase P U) (Algebra.ofId k (Alg k)) ψ z‖ ≤ 2 * residueSize k^3 := by
  classical
  obtain ⟨v,live,sing⟩ := singular
  let l := Fin.init z
  let κ := z (Fin.last 3)
  let V := quadricZeroCentreRatios k
  let t (r : k) := U/(r*(1-r))
  rw [ternaryRatioTrace]
  calc
    _ ≤ ∑ r ∈ V, ‖(∑ x : Vec k 3, ψ (t r*eval x P+dot l x))*ψ (-(κ*r))‖ := norm_sum_le ..
    _ ≤ ∑ _r ∈ V, 2*residueSize k^2 := by
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp hr).2
      rw [norm_mul,AddChar.norm_apply,mul_one]
      exact cubicRatio_projectedBound P hom eff v live sing ψ nt _ (div_ne_zero hu (mul_ne_zero n0 (sub_ne_zero.mpr n1.symm))) l
    _ ≤ residueSize k * (2*residueSize k^2) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      gcongr
      change (V.card:ℝ) ≤ Fintype.card k
      exact_mod_cast Finset.card_le_univ V
    _ = _ := by ring


omit [NeZero (2:k)] [NeZero (3:k)] in
private theorem splitTriangleInner (ψ : AddChar k ℂ) (nt : ψ≠1) (t a : k) (ht : t≠0) :
    (∑ x : Vec k 3, ψ (t*eval x (X 0*X 1*X 2)+dot ![a,0,0] x)) =
      (Fintype.card k:ℂ)*((if a=0 then (Fintype.card k:ℂ) else 0)+(Fintype.card k:ℂ)-1) := by
  classical
  let q : ℂ := Fintype.card k
  let e : k × k × k ≃ Vec k 3 :=
    { toFun := fun p ↦ ![p.1,p.2.1,p.2.2]
      invFun := fun x ↦ (x 0,x 1,x 2)
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by funext i; fin_cases i <;> rfl }
  have orth (d : k) : ∑ z : k, ψ (z*d) = if d=0 then q else 0 := by
    simpa only [q,Nat.cast_ite,Nat.cast_zero] using AddChar.sum_mulShift d (AddChar.IsPrimitive.of_ne_one nt)
  have sumZ (x y : k) : (∑ z : k, ψ (t*(x*y*z)+a*x)) =
      ψ (a*x)*(if x=0 ∨ y=0 then q else 0) := by
    have eq (z : k) : ψ (t*(x*y*z)+a*x) = ψ (a*x)*ψ (z*(t*x*y)) := by
      rw [←ψ.map_add_eq_mul]; congr 1; ring
    simp only [eq,←Finset.mul_sum,orth,mul_eq_zero,ht,false_or]
  have sumY (x : k) : (∑ y : k, ψ (a*x)*(if x=0 ∨ y=0 then q else 0)) =
      ψ (a*x)*q+(if x=0 then q*q-q else 0) := by
    by_cases h : x=0
    · simp [h,q,nsmul_eq_mul]
    · simp [h,mul_ite]
  rw [← e.sum_comp,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  change (∑ x : k, ∑ y : k, ∑ z : k, ψ (t*eval ![x,y,z] (X 0*X 1*X 2)+dot ![a,0,0] ![x,y,z]))=_
  simp only [map_mul,eval_X,dot,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,zero_mul,add_zero]
  change (∑ x : k, ∑ y : k, ∑ z : k, ψ (t*(x*y*z)+(a*x+0*z)))=_
  simp only [zero_mul,add_zero]
  simp_rw [sumZ,sumY]
  rw [Finset.sum_add_distrib,←Finset.sum_mul]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_comm a,orth]
  change _ = q*((if a=0 then q else 0)+q-1)
  ring

omit [NeZero (2:k)] [NeZero (3:k)] in
/-- Along a coordinate axis of the split triangle the ratio frequency
enters only through the character sum over the line minus zero and one. -/
theorem cubicRatio_splitTriangleAxisCharacter (ψ : AddChar k ℂ) (nt : ψ≠1) (U : k)
    (hu : U≠0) (a κ : k) :
    extensionSum (ratioPhase (X 0*X 1*X 2 : Poly k 3) U) (Algebra.ofId k (Alg k)) ψ
      (Fin.snoc ![a,0,0] κ) =
    ((Fintype.card k:ℂ)*((if a=0 then (Fintype.card k:ℂ) else 0)+(Fintype.card k:ℂ)-1))*
      ((if κ=0 then (Fintype.card k:ℂ) else 0)-1-ψ (-κ)) := by
  classical
  let q : ℂ := Fintype.card k
  have full (d : k) : ∑ x : k, ψ (d*x) = if d=0 then q else 0 := by
    simpa only [q,mul_comm d,Nat.cast_ite,Nat.cast_zero] using AddChar.sum_mulShift d (AddChar.IsPrimitive.of_ne_one nt)
  have rat : quadricZeroCentreRatios k=((Finset.univ : Finset k).erase 0).erase 1 := by
    ext x
    simp [quadricZeroCentreRatios,and_comm]
  have punct : (∑ r ∈ quadricZeroCentreRatios k, ψ ((-κ)*r)) =
      (if κ=0 then q else 0)-1-ψ (-κ) := by
    rw [rat]
    have h0 := (Finset.univ.sum_erase_add (fun r : k ↦ ψ ((-κ)*r)) (Finset.mem_univ 0)).trans (full (-κ))
    have h1 := ((Finset.univ : Finset k).erase 0).sum_erase_add (fun r : k ↦ ψ ((-κ)*r))
      (show (1:k) ∈ (Finset.univ : Finset k).erase 0 by simp)
    simp only [neg_eq_zero,mul_zero,AddChar.map_zero_eq_one,mul_one] at h0 h1
    linear_combination h0+h1
  rw [ternaryRatioTrace]
  simp only [Fin.init_snoc,Fin.snoc_last,←neg_mul]
  have eq (r : k) (hr : r ∈ quadricZeroCentreRatios k) :
      (∑ x : Vec k 3, ψ ((U/(r*(1-r)))*eval x (X 0*X 1*X 2)+dot ![a,0,0] x)) =
        (Fintype.card k:ℂ)*((if a=0 then (Fintype.card k:ℂ) else 0)+(Fintype.card k:ℂ)-1) := by
    obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp hr).2
    exact splitTriangleInner ψ nt _ _ (div_ne_zero hu (mul_ne_zero n0 (sub_ne_zero.mpr n1.symm)))
  rw [←punct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun r hr ↦ congrArg (· * ψ ((-κ)*r)) (eq r hr)

omit [NeZero (2:k)] [NeZero (3:k)] in
/-- At zero ratio frequency the split triangle reaches cubic order
on the full coordinate axis. This exact formula holds for all finite
fields, also when nontrivial cubic characters exist. -/
theorem cubicRatio_splitTriangleAxis (ψ : AddChar k ℂ) (nt : ψ≠1) (U : k) (hu : U≠0) (a : k) :
    extensionSum (ratioPhase (X 0*X 1*X 2 : Poly k 3) U) (Algebra.ofId k (Alg k)) ψ
      (Fin.snoc ![a,0,0] 0) =
    ((quadricZeroCentreRatios k).card:ℂ)*(Fintype.card k:ℂ)*
      ((if a=0 then (Fintype.card k:ℂ) else 0)+(Fintype.card k:ℂ)-1) := by
  classical
  rw [ternaryRatioTrace]
  simp only [Fin.init_snoc,Fin.snoc_last,zero_mul,neg_zero,AddChar.map_zero_eq_one,mul_one]
  have eq (r : k) (hr : r ∈ quadricZeroCentreRatios k) :
      (∑ x : Vec k 3, ψ ((U/(r*(1-r)))*eval x (X 0*X 1*X 2)+dot ![a,0,0] x)) =
        (Fintype.card k:ℂ)*((if a=0 then (Fintype.card k:ℂ) else 0)+(Fintype.card k:ℂ)-1) := by
    obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp hr).2
    exact splitTriangleInner ψ nt _ _ (div_ne_zero hu (mul_ne_zero n0 (sub_ne_zero.mpr n1.symm)))
  rw [Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul,mul_assoc]

end DimensionGrowth
