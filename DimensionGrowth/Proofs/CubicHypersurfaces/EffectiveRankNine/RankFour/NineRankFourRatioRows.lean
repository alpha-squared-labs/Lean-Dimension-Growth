/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourRatioCone
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourDualLine

/-! If the original scalar endpoint phase is active, at most one U
fails its ratio bound. This gives the projected middle row even when
the translated tangent line is totally isotropic. -/
public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.NineRankFour
open Pencil
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]

theorem ratio_average (F : Poly k 9) (hom : F.IsHomogeneous 3) (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (C : Poly k 3) (ch : C.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s C) x t)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (h w : Vec k 9)
    (fr : free M B (front (n:=3) w) (back (m:=6) h)) (active : eval h F≠0 ∨ dot w h≠0) :
    ‖scalarPlaneAverage (quadricPhysicalPair F ψ h w)‖≤38*residueSize k^(11/2:ℝ) := by
  obtain ⟨y,g,vy,gg⟩ := freeLifts hom M sym B bh C ch model h w fr
  let Q := residueSize k
  let T := quadricPhysicalPair F ψ h w
  let S (U : k) := ∑ r∈quadricZeroCentreRatios k,T ![U/r,U/(1-r)]
  let scales := univ.filter (fun U : k ↦ U≠0)
  let bad := scales.filter (fun U : k ↦ 2*U*eval h F+dot w h=0)
  have cap : bad.card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    have a := (mem_filter.mp hu).2
    have b := (mem_filter.mp hv).2
    have nz : eval h F≠0 := fun z ↦ (active.resolve_left (not_ne_iff.mpr z)) (by simpa [z] using a)
    apply mul_right_cancel₀ (mul_ne_zero (NeZero.ne (2:k)) nz)
    linear_combination a-b
  have changePair : (∑ s : Vec k 2,T s)=∑ U∈scales,S U := by
    rw [←(finTwoArrowEquiv k).symm.sum_comp,Fintype.sum_prod_type]
    have form (b r : k) : T ((finTwoArrowEquiv k).symm (b,r))=(if b*r*(b+r)≠0 then T ![b,r] else 0) := by
      by_cases h : b*r*(b+r)≠0
      · simp [finTwoArrowEquiv,h]
      · simp [T,quadricPhysicalPair,finTwoArrowEquiv,h]
    simp_rw [form]
    simpa only [and_true,scales,S] using
      quadricZeroCentre_scalarChangeOn (fun _ : k ↦ True) (fun b r ↦ T ![b,r])
  have qp : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have qcard : ((quadricZeroCentreRatios k).card:ℝ)≤Q := by
    change _≤(Fintype.card k:ℝ);exact_mod_cast card_le_univ _
  have each (U : k) (hu : U∈scales) : ‖S U‖≤36*Q^(13/2:ℝ)+(if U∈bad then 2*Q^7 else 0) := by
    by_cases miss : U∈bad
    · rw [ite_eq_left miss]
      have coarse (r : k) : ‖T ![U/r,U/(1-r)]‖≤2*Q^6 := coarse_pair F M sym rk B bh ess _ model ψ nt odd h w _
      have total := (norm_sum_le (quadricZeroCentreRatios k) _).trans (sum_le_sum (fun r _ ↦ coarse r))
      rw [sum_const,nsmul_eq_mul] at total
      exact total.trans (((mul_le_mul_of_nonneg_right qcard (by positivity)).trans_eq (show Q*(2*Q^6)=2*Q^7 by ring)).trans
        (le_add_of_nonneg_left (mul_nonneg (by norm_num) (Real.rpow_nonneg qp.le _))))
    have alive : 2*U*eval h F+dot w h≠0 := fun z ↦ miss (mem_filter.mpr ⟨hu,z⟩)
    rw [ite_eq_right miss,add_zero]
    exact physicalRatio F hom M sym rk B bh ess C ch model h w U (mem_filter.mp hu).2 ψ nt odd (y+U • g)
      (by rw [mulVec_add,mulVec_smul,vy,gg];rfl) alive
  have total := (norm_sum_le scales S).trans (sum_le_sum each)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter] at total
  have keep : scales.filter (·∈bad)=bad := by ext;simp [bad]
  rw [keep,sum_const,nsmul_eq_mul] at total
  have qs : (scales.card:ℝ)≤Q := by change _≤(Fintype.card k:ℝ);exact_mod_cast card_le_univ _
  have bc : (bad.card:ℝ)≤1 := by exact_mod_cast cap
  have easy := add_le_add (mul_le_mul_of_nonneg_right qs (show 0≤36*Q^(13/2:ℝ) by positivity))
    (mul_le_mul_of_nonneg_right bc (show 0≤2*Q^7 by positivity))
  rw [one_mul] at easy
  rw [scalarPlaneAverage,norm_mul,norm_pow,norm_inv,Complex.norm_natCast,changePair]
  change Q⁻¹^2*‖∑ U∈scales,S U‖≤38*Q^(11/2:ℝ)
  apply (mul_le_mul_of_nonneg_left (total.trans easy) (sq_nonneg _)).trans
  have small : Q^7≤Q^(15/2:ℝ) := by rw [←Real.rpow_natCast Q 7];exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have eq : Q*Q^(13/2:ℝ)=Q^(15/2:ℝ) := by rw [show (15/2:ℝ)=1+13/2 by norm_num,Real.rpow_add qp,Real.rpow_one]
  have eq' : Q^(15/2:ℝ)=Q^2*Q^(11/2:ℝ) := by
    rw [show (15/2:ℝ)=((2:ℕ):ℝ)+11/2 by norm_num,Real.rpow_add qp,Real.rpow_natCast]
  rw [show Q*(36*Q^(13/2:ℝ))=36*Q^(15/2:ℝ) by rw [←eq];ring]
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ)≤2))) (sq_nonneg (Q⁻¹))).trans_eq
  rw [eq'];field_simp
  ring

theorem ratio_free_rows (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k →
    ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=4 →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
    ∀ (C : Poly k 3),C.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s C) x t) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦
      if free M B (front (n:=3) (back z)) (back (m:=6) (front z)) ∧ (eval (front z) F≠0 ∨ dot (back z) (front z)≠0)
      then scalarPlaneAverage (quadricPhysicalPair F ψ (front z) (back z)) else 0) A b := by
  obtain ⟨A,b,p,nn,rows⟩ := free_middle_rows projection 38 (by norm_num)
  refine ⟨A,b,max p 2,nn,?_⟩
  intro k _ _ _ _ char F hom M sym rk B bh ess C ch model ψ nt
  let P (z : Vec k (9+9)) := free M B (front (n:=3) (back z)) (back (m:=6) (front z)) ∧
    (eval (front z) F≠0 ∨ dot (back z) (front z)≠0)
  have fit := rows k ((le_max_left ..).trans_lt char) F hom M sym rk B bh ess _ model ψ nt P (fun _ h ↦ h.1) (by
    intro z hz
    simpa only [quadricPhysical_regularAverage] using
      ratio_average F hom M sym rk B bh ess C ch model ψ nt (by omega) _ _ hz.1 hz.2)
  simpa only [P,quadricPhysical_regularAverage] using fit

end DimensionGrowth.NineRankFour
