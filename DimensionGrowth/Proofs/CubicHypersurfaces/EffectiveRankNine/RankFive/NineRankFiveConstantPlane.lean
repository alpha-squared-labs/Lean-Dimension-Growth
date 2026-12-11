/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquareBoundary
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveProductLevel
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalCentre
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! For the rank-five square boundary, the normal coordinate y has at
most two compatible values. On each corresponding plane the last normal
coordinate carries a nonzero cubic or a generically nonzero quadratic.
The two original endpoint omissions depend only on y. -/

public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem nineRankFive_constantPlaneSum {k : Type} [Field k] [Fintype k] (char : 3<ringChar k)
    (F : Poly k 9) (M : Mat k 6) (sym : M.IsSymm) (rank : M.rank=5)
    (B : Fin 6 → Poly k 3) (c : Poly k 3) (hc : c.IsHomogeneous 3)
    (leading : squareW3 c≠0 ∨ squareLinearZ c≠0)
    (indep : ∀ y z w : k,quadricZeroCentreOutputs B ![y,z,w]=quadricZeroCentreOutputs B ![y,z,0])
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun u ↦ eval u c) x t)
    (σ : k) (ns : σ≠0) (v : Vec k 6) (l : Vec k 3) (u d μ : k)
    (compatible : ∀ t : Vec k 3,v+σ • quadricZeroCentreOutputs B t∈M.mulVecLin.range → (t 0)^2=μ)
    (ψ : AddChar k ℂ) (nt : ψ≠1) :
    ‖∑ t : Vec k 3,if t 0≠0 ∧ (t 0+u≠0 ∧ t 0+d≠0) then quadricCentredRay F ψ σ v l t else 0‖≤
      6*residueSize k^5 := by
  let q := residueSize k
  let mask (y : k) := y≠0 ∧ (y+u≠0 ∧ y+d≠0)
  let T (y z : k) := ∑ w : k,ψ (σ*eval ![y,z,w] c+dot l ![y,z,w])
  let V (y z : k) := v+σ • quadricZeroCentreOutputs B ![y,z,0]
  let G (y z : k) := phaseSum ψ Set.univ (fun x : Vec k 6 ↦ quad ((σ*y) • M) x +dot (V y z) x)
  have bound (y z : k) (ny : y≠0) : ‖G y z‖≤q^(7/2:ℝ) := by
    let Q := (σ*y) • M
    have gauss := quadratic_rank_radical ψ nt (by omega) Q (sym.smul _) (V y z)
    have rk : Q.rank=5 := (rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero ns ny))).trans rank
    by_cases yes : ∀ x,Q *ᵥ x=0 → dot (V y z) x=0
    · simpa only [G,Q,rk,Nat.cast_ofNat,show (6:ℝ)-5/2=7/2 by norm_num] using (gauss.1 yes).le
    · push Not at yes
      change ‖phaseSum ψ Set.univ (fun x ↦ quad Q x+dot (V y z) x)‖≤_
      rw [gauss.2 yes,norm_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have factor (y z w : k) : quadricCentredRay F ψ σ v l ![y,z,w]=G y z * ψ (σ*eval ![y,z,w] c+dot l ![y,z,w]) := by
    unfold quadricCentredRay G phaseSum
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    rw [ite_eq_left (Set.mem_univ _),←AddChar.map_add_eq_mul,model,quadricZeroCentreModel,indep]
    apply congrArg ψ
    let W := quadricZeroCentreOutputs B ![y,z,0]
    change σ*(y*(x ⬝ᵥ (M *ᵥ x))+W ⬝ᵥ x+eval ![y,z,w] c)+v ⬝ᵥ x+dot l ![y,z,w]=
      (x ⬝ᵥ (((σ*y) • M) *ᵥ x)+(v+σ • W) ⬝ᵥ x)+(σ*eval ![y,z,w] c+dot l ![y,z,w])
    rw [smul_mulVec,dotProduct_smul,add_dotProduct,smul_dotProduct]
    simp only [smul_eq_mul]
    ring
  let Y := univ.filter fun y : k ↦ y^2=μ
  have two : Y.card≤2 := by
    have eq : (Y.card:ℤ)=quadraticChar k μ+1 := by
      simpa only [Y,Set.toFinset_ofPred] using quadraticChar_card_sqrts (by omega : ringChar k≠2) μ
    rcases quadraticChar_isQuadratic k μ with h|h|h <;> omega
  let row (y : k) := ∑ z : k,∑ w : k,if mask y then quadricCentredRay F ψ σ v l ![y,z,w] else 0
  have dead (y : k) (hy : y∉Y) : row y=0 := by
    apply sum_eq_zero
    intro z _
    apply sum_eq_zero
    intro w _
    by_cases hit : mask y
    · rw [ite_eq_left hit]
      apply quadricCentredRay_vanish_of_incompatible F M sym B _ model ψ nt (by omega) σ ns v l _ hit.1
      exact fun h ↦ hy (mem_filter.mpr ⟨mem_univ _,compatible _ h⟩)
    · rw [ite_eq_right hit]
  have qpos : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have line (y : k) : ‖row y‖≤3*q^5 := by
    by_cases hit : mask y
    swap
    · simpa only [row,ite_eq_right hit,sum_const_zero,norm_zero] using (by positivity : 0≤3*q^5)
    have id : row y=∑ z : k,G y z*T y z := by
      simp only [row,ite_eq_left hit,factor,T,mul_sum]
    rw [id]
    calc
      _ ≤ ∑ z : k, q^(7/2:ℝ)*‖T y z‖ := (norm_sum_le ..).trans (sum_le_sum fun z _ ↦ by
          rw [norm_mul];exact mul_le_mul_of_nonneg_right (bound _ _ hit.1) (norm_nonneg _))
      _ = q^(7/2:ℝ)*∑ z : k, ‖T y z‖ := (mul_sum ..).symm
      _ ≤ q^(7/2:ℝ)*(3*q^(3/2:ℝ)) := mul_le_mul_of_nonneg_left
        (squareBoundary_normalLineBudget c hc leading char ψ nt σ ns l y) (Real.rpow_nonneg qpos.le _)
      _ = 3*q^5 := by rw [mul_left_comm,←Real.rpow_add qpos];norm_num
  let E : (k × k × k) ≃ Vec k 3 := {
    toFun := fun a ↦ ![a.1,a.2.1,a.2.2]
    invFun := fun t ↦ (t 0,t 1,t 2)
    left_inv := by rintro ⟨x,y,z⟩;rfl
    right_inv := by intro t;funext i;fin_cases i <;> rfl }
  rw [←E.sum_comp,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  change ‖∑ y : k,row y‖≤6*q^5
  rw [←sum_subset (subset_univ Y) (fun t _ h ↦ dead t h)]
  calc
    _ ≤ ∑ _ ∈ Y,3*q^5 := (norm_sum_le ..).trans (sum_le_sum fun y _ ↦ line y)
    _ ≤ 2*(3*q^5) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast two) (by positivity)
    _ = _ := by ring

end DimensionGrowth
