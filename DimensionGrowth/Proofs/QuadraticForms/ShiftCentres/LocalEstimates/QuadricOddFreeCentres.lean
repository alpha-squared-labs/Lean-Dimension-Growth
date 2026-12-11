/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularZeroLevelMask
import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilRegularCentre

/-! The five original normal and scalar variables on a free radical
zero level. The fixed-pair ray saving survives the scalar normalization. -/

public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem quadricOddRadical_freeBound (N : ℕ) :
    ∃ (A : ℝ) (p₀ : ℕ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)], p₀<ringChar k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → ∀ (M : Mat k N), M.IsSymm → M.rank<N → Odd M.rank →
      ∀ (B : Fin N → Poly k 3), (∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
      ∀ (c : Poly k 3), c.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z c) x t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (d v : Vec k N) (p l : Vec k 3),
      (∀ c : M.mulVecLin.ker,c.val ⬝ᵥ v=0 ∧ eval p (quadricRadicalOutputMap M B c)=0) →
      ‖quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ d v p l‖≤
        A*residueSize k^((N:ℝ)-M.rank/2+3/2) := by
  obtain ⟨A,p₀,pa,cone⟩ := quadricOddRadical_zeroCone N
  refine ⟨A,max p₀ 2,pa,?_⟩
  intro k _ _ _ _ char F cub M sym sing odd B bh ess c ch model ψ nt d v p l free
  let q := residueSize k
  let Y := A*q^((N:ℝ)-M.rank/2+3/2)
  let h := Fin.append d p
  let w := Fin.append v l
  let mask (t : Vec k 3) := t 0≠0
  let keep (t : Vec k 3) := t 0≠0 ∧ quadricRadicalZeroLevel M B t
  let S := {x : Vec k (N+3) | mask (back (m:=N) x)}
  let T (a b : k) := phaseSum ψ {x | appendMask S h x ∧ a*b*(a+b)≠0 ∧ keep (back (m:=N) (x+(b/(a+b)) • h))}
    (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x)
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have bound (a b : k) : ‖T a b‖≤Y := by
    by_cases good : a*b*(a+b)≠0
    swap
    · simpa only [T,phaseSum,Set.mem_ofPred_eq,good,false_and,and_false,ite_false,sum_const_zero,norm_zero]
        using mul_nonneg pa.le (Real.rpow_nonneg qp.le ((N:ℝ)-M.rank/2+3/2))
    have den := right_ne_zero_of_mul good
    let ρ := b/(a+b)
    let f := w+((a+b)*ρ*(1-ρ)) • gradientAt F h
    have test := Pencil.normalCentre_fixedPair_dimension ψ cub mask keep h w a b den
    dsimp only at test
    have raw := cone k ((le_max_left ..).trans_lt char) F M sym sing odd B bh ess c ch model (a+b) den
      (-(ρ*p 0)) ((1-ρ)*p 0) (front (n:=3) f) (back (m:=N) f) ψ nt
    have eq : T a b=phaseSum ψ {x | appendMask S h x ∧ keep (back (m:=N) (x+ρ • h))}
      (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x) := by
      unfold T
      apply congrArg (fun D ↦ phaseSum ψ D _)
      ext x
      exact and_congr_right fun _ ↦ and_iff_right good
    rw [eq,test,norm_mul,AddChar.norm_apply,one_mul]
    have ends (t : Vec k 3) : mask (t-ρ • back (m:=N) h) ∧ mask (t+(1-ρ) • back (m:=N) h) ↔
      t 0+ -(ρ*p 0)≠0 ∧ t 0+(1-ρ)*p 0≠0 := by
      have hp : back (m:=N) h=p := funext fun i ↦ Fin.append_right ..
      rw [hp];simp [mask,sub_eq_add_neg]
    apply le_trans _ raw
    apply le_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    by_cases hkeep : keep t ∧ (mask (t-ρ • back (m:=N) h) ∧ mask (t+(1-ρ) • back (m:=N) h))
    · rw [ite_eq_left hkeep,ite_eq_left ⟨hkeep.1,(ends t).mp hkeep.2⟩]
      rfl
    · rw [ite_eq_right hkeep,ite_eq_right (fun hit ↦ hkeep ⟨hit.1,(ends t).mpr hit.2⟩)]
  rw [quadricRegularCentre_eq_zeroLevel F M sym B bh _ model ψ nt (by omega) d v p l free]
  change ‖(Fintype.card k:ℂ)⁻¹^2*∑ a : k,∑ b : k,T a b‖≤Y
  rw [norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  have sumBound : ‖∑ a,∑ b,T a b‖≤q*(q*Y) := by
    apply (norm_sum_le ..).trans
    apply (sum_le_sum fun a _ ↦ (norm_sum_le ..).trans (sum_le_sum fun b _ ↦ bound a b)).trans_eq
    simp [q,residueSize]
  exact (mul_le_mul_of_nonneg_left sumBound (sq_nonneg q⁻¹)).trans_eq (by field_simp)

end DimensionGrowth
