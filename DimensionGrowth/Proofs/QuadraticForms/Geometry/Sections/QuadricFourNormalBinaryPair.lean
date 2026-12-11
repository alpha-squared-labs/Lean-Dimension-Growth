/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricNormalBinarySection
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalTangentShear
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalGauss

/-! At a regular pair of scalars, the two smooth binary directions and
the nonsingular tangent coordinates sum independently once the remaining
two normal coordinates are fixed. Both prescribed endpoints depend only
on the frozen marked coordinate. -/
public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.QuadricFourNormal
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {n N : ℕ}

omit [NeZero (2:k)] [NeZero (3:k)] in
private theorem pure_tangent (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (M : Mat k N) (sym : M.IsSymm) (rank : M.rank=N) (d v : Vec k N) (a p b r : k)
    (reg : b*a+r*(a+p)≠0) :
    ‖∑ x : Vec k N,ψ (b*(a*quad M x)+r*((a+p)*quad M (x+d))+dot v x)‖ ≤ residueSize k^((N:ℝ)/2) := by
  let t : Vec k 4 := fun _ ↦ a
  let h : Vec k 4 := fun _ ↦ p
  have bound := tangent ψ nt odd M sym 0 (fun _ ↦ 0) d v h t b r 0 reg
  have exp : (N:ℝ)-M.rank/2=N/2 := by rw [rank];ring
  have eq (x : Vec k N) : dot x 0=0 := dotProduct_zero _
  simp only [block,LinearMap.zero_apply,eq,mul_zero,add_zero,t,h,Pi.add_apply,exp] at bound
  exact bound.trans (by split_ifs;exact le_rfl;exact Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem separated_pair (weil : Claim.smoothLeadingFormSum) (large : 3<ringChar k) (size : 6<Fintype.card k)
    (F : Poly k n) (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4) (M : Mat k N) (sym : M.IsSymm) (rank : M.rank=N)
    (C : Poly k 4) (hom : C.IsHomogeneous 3) (sq : Squarefree (geometric (linearPullback (flagTailLift (k:=k) (b:=3)) C)))
    (model : ∀ x t,eval (L.symm (x,t)) F=t 0*quad M x+eval t C)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h w : Vec k n) (b r : k) (good : b+r≠0) :
    ‖phaseSum ψ {x | appendMask {y | (L y).2 0≠0} h x ∧ coeff (L h).2 (L x).2 b r≠0}
      (fun x ↦ b*eval x F+r*eval (x+h) F+dot w x)‖ ≤ 4*residueSize k^((N:ℝ)/2+3) := by
  obtain ⟨E,D,dh,head,form,nz,smooth⟩ := reduced_normal_frame large size C hom sq
  let d := (L h).1
  let p := E (L h).2
  let v := normalCovector L w
  let l := tangentCovector L w
  let u := normalCovector E l
  let g := tangentCovector E l
  let st (x : Vec k N) (z : Vec k 2) := b*(z 0*quad M x)+r*((z 0+p.2 0)*quad M (x+d))+dot v x
  let normal (y z : Vec k 2) := b*eval (Fin.append y z) D+r*eval (Fin.append (y+p.1) (z+p.2)) D+dot u y
  let mask (z : Vec k 2) := (z 0≠0 ∧ z 0+p.2 0≠0) ∧ b*z 0+r*(z 0+p.2 0)≠0
  have first (y z : Vec k 2) : (E.symm (y,z)) 0=z 0 := (head _).symm.trans (by rw [E.apply_symm_apply])
  have shift (x y z) : L.symm (x,E.symm (y,z))+h=L.symm (x+d,E.symm (y+p.1,z+p.2)) := by
    apply L.injective
    rw [map_add,L.apply_symm_apply,L.apply_symm_apply]
    refine Prod.ext rfl (E.injective ?_)
    change E (E.symm (y,z)+(L h).2)=E (E.symm (y+p.1,z+p.2))
    rw [map_add,E.apply_symm_apply,E.apply_symm_apply]
    rfl
  have agree (x y z) : (appendMask {a | (L a).2 0≠0} h (L.symm (x,E.symm (y,z))) ∧
      coeff (L h).2 (L (L.symm (x,E.symm (y,z)))).2 b r≠0) ↔ mask z := by
    simp only [appendMask,Set.mem_ofPred_eq,shift,L.apply_symm_apply,first,coeff,Pi.add_apply,mask,←head (L h).2]
    rfl
  have phase (x y z) : b*eval (L.symm (x,E.symm (y,z))) F+r*eval (L.symm (x,E.symm (y,z))+h) F+dot w (L.symm (x,E.symm (y,z))) =
      st x z+normal y z+dot g z := by
    rw [shift,model,model,first,first,←form,←form,endpoint_dualFrame,endpoint_dualFrame E]
    simp only [st,normal,Pi.add_apply,v,l,u,g]
    ring
  let inner (z : Vec k 2) := (∑ x : Vec k N,ψ (st x z))*(∑ y : Vec k 2,ψ (normal y z))*ψ (dot g z)
  have sumEq : phaseSum ψ {x | appendMask {y | (L y).2 0≠0} h x ∧ coeff (L h).2 (L x).2 b r≠0}
      (fun x ↦ b*eval x F+r*eval (x+h) F+dot w x)= ∑ z : Vec k 2,if mask z then inner z else 0 := by
    unfold phaseSum
    rw [←L.symm.toEquiv.sum_comp,Fintype.sum_prod_type]
    conv_lhs => enter [2,x]; rw [←E.symm.toEquiv.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun z _ ↦ ?_
    simp only [LinearEquiv.coe_toEquiv,Set.mem_ofPred_eq,agree,phase]
    split_ifs with yes
    · simp only [inner,AddChar.map_add_eq_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      exact sum_comm
    · simp
  have tame : Nat.Coprime 3 (ringChar k) := (Nat.coprime_primes (by decide) (CharP.char_is_prime k (ringChar k))).2 large.ne
  have cap (z : Vec k 2) (hz : mask z) : ‖inner z‖≤residueSize k^((N:ℝ)/2)*(4*residueSize k) := by
    have tang := pure_tangent ψ nt (by omega) M sym rank d v (z 0) (p.2 0) b r hz.2
    have bin := shiftedSmoothCubic_complete weil ψ nt D dh tame nz smooth p.1 u z p.2 b r good
    rw [show inner z=_ from rfl,norm_mul,norm_mul,AddChar.norm_apply,mul_one]
    apply mul_le_mul tang _ (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    norm_num at bin
    exact bin
  rw [sumEq]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ : Vec k 2,residueSize k^((N:ℝ)/2)*(4*residueSize k) := sum_le_sum fun z _ ↦ by
      split_ifs with hz
      · exact cap z hz
      · rw [norm_zero];unfold residueSize;positivity
    _ = _ := by
      let q := residueSize k
      have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
      simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
      change q^2*(q^((N:ℝ)/2)*(4*q))=4*q^((N:ℝ)/2+3)
      rw [Real.rpow_add qp,Real.rpow_ofNat]
      ring

end DimensionGrowth.QuadricFourNormal
