/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalPairBound
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOddRadicalIntrinsic

/-! In ten variables a fixed-pair bound of order q^6 gives the required
original regular rows by physical Fourier support. At transverse rank six
one nonzero radical polynomial gives this bound uniformly. -/

public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem quadricTen_blockRows_of_fibreCount (projection : Claim.projectScalarStrata) (gauss : Claim.quadraticAndScalarSums) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
      p₀≤ringChar k → 3<Fintype.card k → ∀ (F : Poly k (7+3)),F.IsHomogeneous 3 → effective F=10 →
      ∀ (M : Mat k 7), M.IsSymm → ∀ (B : Fin 7 → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      (∀ (d v : Vec k 7) (p : Vec k 3) (u r : k),u+r≠0 →
        ((Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p u r∈M.mulVecLin.range).card:ℝ)
          ≤8*residueSize k^((M.rank:ℝ)/2-1)) →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (10+10) ↦
        scalarPiece ψ F {y | (back (m:=7) y : Vec k 3) 0≠0} (fun _ _ a r ↦ a*r*(a+r)≠0)
          (front z) (back z)) A b := by
  obtain ⟨K,b,p,nk,reg⟩ := quadricTen_regular_of_pairBound projection 8 (by norm_num)
  obtain ⟨a,zero⟩ := quadricZeroCentre_original_rankInput_rows 7 (by decide)
  refine ⟨32+K,a+b,p+3,by linarith,?_⟩
  intro k _ _ _ _ char size F hom full M sym B bh pos cap C model ψ nt
  have first := zero k size F hom full M sym B bh pos (Or.inr gauss) C model ψ nt
  have second := reg k (by omega) F hom ψ nt (by
    intro h w s
    by_cases yes : s 0*s 1*(s 0+s 1)≠0
    swap
    · rw [quadricPhysicalPair,ite_eq_right yes,norm_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have odd : ringChar k≠2 := by omega
    have bound := quadricPhysicalPair_fibreBound F M sym B C model ψ nt odd
      (front h) (front w) (back h) (back w) s
    rw [show Fin.append (front (m:=7) h) (back h)=h from Fin.append_castAdd_natAdd,
      show Fin.append (front (m:=7) w) (back w)=w from Fin.append_castAdd_natAdd] at bound
    apply bound.trans
    let q := residueSize k
    have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
    apply (mul_le_mul_of_nonneg_right (cap _ _ _ _ _ (right_ne_zero_of_mul yes)) (Real.rpow_nonneg qp.le _)).trans_eq
    change 8*q^((M.rank:ℝ)/2-1)*q^((7:ℝ)-M.rank/2)=8*q^(6:ℝ)
    rw [mul_assoc,←Real.rpow_add qp]
    congr 2
    ring)
  exact quadricCentre_originalRows_add nk F ψ first second

theorem quadricTen_rankSix_originalRows (projection : Claim.projectScalarStrata) (gauss : Claim.quadraticAndScalarSums) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
      p₀≤ringChar k → 3<Fintype.card k → ∀ (F : Poly k (7+3)),F.IsHomogeneous 3 → effective F=10 →
      ∀ (M : Mat k 7), M.IsSymm → M.rank=6 → ∀ (B : Fin 7 → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (10+10) ↦
        scalarPiece ψ F {y | (back (m:=7) y : Vec k 3) 0≠0} (fun _ _ a r ↦ a*r*(a+r)≠0)
          (front z) (back z)) A b := by
  obtain ⟨A,b,p,nn,table⟩ := quadricTen_blockRows_of_fibreCount projection gauss
  refine ⟨A,b,p,nn,?_⟩
  intro k _ _ _ _ char size F hom full M sym rank B bh pos C model ψ nt
  have ess := quadricZeroCentre_tangentEssential_of_effective size F hom full M sym B C model
  apply table k char size F hom full M sym B bh pos _ C model ψ nt
  intro d v s u r den
  have cap := quadricRegularCentre_compatible_normal_card M sym B bh ess (by omega) d v s u r den
  have c : (Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t s u r∈M.mulVecLin.range).card≤2*(Fintype.card k)^2 := by
    simpa only [←Set.ncard_coe_finset,Finset.coe_filter,Finset.mem_univ,true_and] using cap
  rw [rank,show ((6:ℕ):ℝ)/2-1=2 from by norm_num,Real.rpow_two]
  change _≤8*(Fintype.card k:ℝ)^2
  exact_mod_cast c.trans (Nat.mul_le_mul_right _ (by decide : 2≤8))

end DimensionGrowth
