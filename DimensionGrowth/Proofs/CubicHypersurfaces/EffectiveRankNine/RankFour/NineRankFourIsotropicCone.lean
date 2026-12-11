/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourRayBound
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourConeDirections

/-! For a translated frequency with nonisotropic lift, every compatible
normal ray has a nonzero reciprocal coefficient. The radical quadric
provides at most four times q projective directions. -/
public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.NineRankFour

theorem nonisotropic_centre :
    ∃ (A : ℝ) (p₀ : ℕ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
    ∀ (F : Poly k 9) (M : Mat k 6),M.IsSymm → M.rank=4 →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
    ∀ (C : Poly k 3),C.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s C) x t) →
    ∀ (v y : Vec k 6),M*ᵥy=v → quad M y≠0 → ∀ (l : Vec k 3) (σ u w : k),σ≠0 →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
      ‖∑ t : Vec k 3,if t 0≠0 ∧ (t 0+u≠0 ∧ t 0+w≠0) then quadricCentredRay F ψ σ v l t else 0‖
        ≤ A*residueSize k^(11/2:ℝ) := by
  obtain ⟨A,p,pos,ray⟩ := normalizedRay_bound
  refine ⟨4*A,max p 2,by positivity,?_⟩
  intro k _ _ char F M sym rank B bh ess C ch model v y vy iso l σ u w ns ψ nt
  let g (t : Vec k 3) := if t 0≠0 ∧ (t 0+u≠0 ∧ t 0+w≠0) then quadricCentredRay F ψ σ v l t else 0
  have live (t : Vec k 3) (hit : g t≠0) : t 0≠0 ∧ quadricZeroCentreOutputs B t∈M.mulVecLin.range := by
    have mask : t 0≠0 ∧ (t 0+u≠0 ∧ t 0+w≠0) := by by_contra h;exact hit (ite_eq_right h)
    refine ⟨mask.1,?_⟩
    by_contra h
    have outside : v+σ • quadricZeroCentreOutputs B t∉M.mulVecLin.range := by
      intro on
      have sc := M.mulVecLin.range.sub_mem on (show v∈M.mulVecLin.range from ⟨y,vy⟩)
      rw [add_sub_cancel_left] at sc
      exact h ((Submodule.smul_mem_iff _ ns).mp sc)
    exact hit ((ite_eq_left mask).trans (quadricCentredRay_vanish_of_incompatible F M sym B _ model ψ nt
      (by omega) σ ns v l t mask.1 outside))
  have qp : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  have byRay (q : Vec k 3) (first : q 0=1) (hb : quadricZeroCentreOutputs B q∈M.mulVecLin.range) :
      ‖∑ t : k,g (t • q)‖≤A*residueSize k^(9/2:ℝ) := by
    obtain ⟨b,lift⟩ := hb
    simpa only [g,Pi.smul_apply,smul_eq_mul,first,mul_one] using
      ray k ((le_max_left ..).trans_lt char) F M sym rank B bh C ch model q first b v y lift vy l σ u w ns
        (Or.inr (Or.inr iso)) ψ nt
  apply (coneDirections M sym rank B bh ess g live _ (mul_nonneg pos.le (Real.rpow_nonneg qp.le _)) byRay).trans_eq
  rw [show (11/2:ℝ)=1+9/2 by norm_num,Real.rpow_add qp,Real.rpow_one]
  ring

end DimensionGrowth.NineRankFour
