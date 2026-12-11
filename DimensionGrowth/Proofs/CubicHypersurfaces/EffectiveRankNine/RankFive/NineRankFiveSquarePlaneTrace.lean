/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquarePlanePhase
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums

/-! At a fixed compatible nonzero y the tangential Gauss factor is the
same throughout the plane. A nonconstant quartic saves half a power on
its two unrestricted normal coordinates. -/
public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.NineSquarePlane
variable {k : Type} [Field k] [Fintype k]

theorem planeTrace (high : 4<ringChar k) (F : Poly k 9) (M : Mat k 6) (sym : M.IsSymm) (rank : M.rank=5)
    (J : Vec k 6 →ₗ[k] Vec k 6) (right : ∀ w∈M.mulVecLin.range,M *ᵥ J w=w)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun u ↦ eval u c) x t)
    (σ y : k) (ns : σ≠0) (ny : y≠0) (v : Vec k 6) (l : Vec k 3)
    (hit : ∀ z,v+σ • quadricZeroCentreOutputs B (normal y z)∈M.mulVecLin.range)
    (ψ : AddChar k ℂ) (nt : ψ≠1) :
    let T := ∑ z : Vec k 2,quadricCentredRay F ψ σ v l (Fin.cons y z)
    ‖T‖≤residueSize k^(11/2:ℝ) ∧
      (¬(∀ z,completed M J B c σ y v l z=completed M J B c σ y v l 0) →
        ‖T‖≤3*residueSize k^(5:ℝ)) := by
  intro T
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have odd : ringChar k≠2 := by omega
  let G := ((quadraticChar k (σ*y):ℂ)^M.rank*∑ x : Vec k 6,ψ (quad M x))
  have gauss : ‖G‖=q^(7/2:ℝ) := by
    have unit : ‖(quadraticChar k (σ*y):ℂ)‖=1 := by
      rcases quadraticChar_isQuadratic k (σ*y) with z|z|z
      all_goals first | exact (mul_ne_zero ns ny (quadraticChar_eq_zero_iff.mp z)).elim | rw [z];norm_num
    have eq := (quadratic_rank_radical ψ nt odd M sym 0).1 (fun _ _ ↦ by simp [dot])
    rw [show G=_ from rfl,norm_mul,norm_pow,unit,one_pow,one_mul]
    simpa [q,phaseSum,dot,rank,show (6:ℝ)-5/2=7/2 by norm_num] using eq
  obtain ⟨P,degree,values⟩ := polynomial M J B bh c ch σ y v l
  have factor : T=phaseSum ψ Set.univ (fun z ↦ eval z P)*G := by
    let e := LinearEquiv.smulOfUnit (R:=k) (M:=Vec k 2) (Units.mk0 y ny)
    change (∑ z : Vec k 2,quadricCentredRay F ψ σ v l (Fin.cons y z))=_
    rw [←e.toEquiv.sum_comp]
    simp only [phaseSum,Set.mem_univ,ite_true,sum_mul]
    apply sum_congr rfl
    intro z _
    have eq : Fin.cons y (e.toEquiv z)=normal y z := by
      funext i
      cases i using Fin.cases with
      | zero => simp [normal]
      | succ j => rfl
    rw [eq,values]
    exact stationary F M sym J right B c model σ y ns ny v l z (hit z) ψ nt odd
  rw [factor,norm_mul,gauss]
  constructor
  · have size : ‖phaseSum ψ Set.univ (fun z ↦ eval z P)‖≤q^2 := by
      simp only [phaseSum,Set.mem_univ,ite_true]
      exact (norm_sum_le ..).trans_eq (by simp [AddChar.norm_apply,Vec,q,residueSize])
    apply (mul_le_mul_of_nonneg_right size (Real.rpow_nonneg qp.le _)).trans_eq
    rw [←Real.rpow_natCast q 2,←Real.rpow_add qp]
    norm_num [q]
  · intro vary
    have pos : 0<P.totalDegree := Nat.pos_of_ne_zero fun eq ↦ vary (fun z ↦ by
      rw [←values,←values,totalDegree_eq_zero_iff_eq_C.mp eq,eval_C,eval_C])
    have weil := topTwist_fullGridPolynomial P pos (degree.trans_lt high) ψ nt
    have normed : ‖phaseSum ψ Set.univ (fun z ↦ eval z P)‖≤3*q^(3/2:ℝ) := by
      apply weil.trans
      rw [show ((2:ℕ):ℝ)-1/2=3/2 by norm_num]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show P.totalDegree-1≤3 by omega)) (Real.rpow_nonneg qp.le _)
    apply (mul_le_mul_of_nonneg_right normed (Real.rpow_nonneg qp.le _)).trans_eq
    rw [mul_assoc,←Real.rpow_add qp]
    norm_num [q]

end DimensionGrowth.NineSquarePlane
