/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSignedGeometricIsotropic
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricCentreSurfacePresentation
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOddTorusCentreSum

/-! Return from the signed surface trace to the full physical tangential
sum at a fixed pair of original scalars, preserving both endpoint masks. -/
public noncomputable section
open MvPolynomial Finset Matrix
open scoped Classical
namespace DimensionGrowth

theorem quadricOdd_geometricLevelSum_onRegularNormals (N : ℕ) : ∃ (A : ℝ) (p : ℕ),0 < A ∧
    ∀ (k : Type) [Field k] [Fintype k],p < ringChar k →
    ∀ (F : Poly k (N+3)) (M : Mat k N),M.IsSymm → Odd M.rank →
    ∀ (B : Fin N → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → ∀ (c : Poly k 3),c.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun u ↦ eval u c) x t) →
    ∀ (Q : Poly k 3),Q.IsHomogeneous 2 → ∀ (g h : Vec (Alg k) 3),g 0=0 → eval g (geometric Q)=0 →
    eval (h+g) (geometric Q)≠eval h (geometric Q) →
    ∀ (σ : k),σ≠0 → ∀ (v : Vec k N) (l : Vec k 3) (u d μ : k),
    (∀ t : Vec k 3,t 0≠0 → (v+σ • quadricZeroCentreOutputs B t∈M.mulVecLin.range ↔ eval t Q=μ)) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    ‖∑ t : Vec k 3,if t 0≠0 ∧ (t 0+u≠0 ∧ t 0+d≠0) then quadricCentredRay F ψ σ v l t else 0‖≤
      A*residueSize k^((N:ℝ)-M.rank/2+3/2) := by
  obtain ⟨K,p,surface⟩ := quadricSignedLevelSum_geometricIsotropic 5
  refine ⟨(K:ℝ)+1,max p 2,by positivity,?_⟩
  intro k _ _ high F M sym rank B bh c ch model Q qh g h head iso smooth σ ns v l u d μ compatible ψ nt
  let q := residueSize k
  let α := (N:ℝ)-M.rank/2
  have qp : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have odd : ringChar k≠2 := by omega
  obtain ⟨P,deg,pres⟩ := quadricCentre_surface_presentation F M sym B bh c ch model σ ns v l
  let χ := (quadraticChar k).ringHomComp (Int.castRingHom ℂ)
  let G := ∑ x : Vec k N,ψ (quad M x)
  have power (y : k) : χ y^M.rank=χ y := by
    change (quadraticChar k y:ℂ)^M.rank=(quadraticChar k y:ℂ)
    rcases quadraticChar_isQuadratic k y with ny|ny|ny
    · rw [ny,Int.cast_zero,zero_pow rank.pos.ne']
    · simp [ny]
    · simp only [ny,Int.cast_neg,Int.cast_one];exact rank.neg_one_pow
  have unit : ‖χ σ‖=1 := by
    change ‖(quadraticChar k σ:ℂ)‖=1
    rcases quadraticChar_isQuadratic k σ with z|z|z
    all_goals first | exact (ns (quadraticChar_eq_zero_iff.mp z)).elim | rw [z];norm_num
  have gauss : ‖G‖=q^α := by
    have eq := (quadratic_rank_radical ψ nt odd M sym 0).1 (fun _ _ ↦ by simp [dot])
    simpa [G,q,α,phaseSum,dot] using eq
  have total : (∑ t : Vec k 3,if t 0≠0 ∧ (t 0+u≠0 ∧ t 0+d≠0) then quadricCentredRay F ψ σ v l t else 0)=
      (χ σ*G)*quadricSignedLevelSum (Q-C μ) P u d ψ := by
    rw [quadricSignedLevelSum,mul_sum]
    apply sum_congr rfl
    intro t _
    simp only [map_sub,eval_C,sub_eq_zero]
    by_cases on : t 0≠0 ∧ (t 0+u≠0 ∧ t 0+d≠0)
    · rw [ite_eq_left on]
      by_cases member : eval t Q=μ
      · rw [ite_eq_left ⟨on.1,member,on.2⟩,pres ψ nt odd t on.1 ((compatible t on.1).mpr member)]
        change ψ _*(χ (σ*t 0)^M.rank*G)=(χ σ*G)*(χ (t 0)*ψ _)
        rw [power,map_mul]
        ring
      · rw [ite_eq_right (fun hit ↦ member hit.2.1),mul_zero]
        exact quadricCentredRay_vanish_of_incompatible F M sym B _ model ψ nt odd σ ns v l t on.1
          (fun hit ↦ member ((compatible t on.1).mp hit))
    · rw [ite_eq_right on,ite_eq_right (fun hit ↦ on ⟨hit.1,hit.2.2⟩),mul_zero]
  have bound := surface k ((le_max_left ..).trans_lt high) Q P qh deg g h head iso smooth μ u d ψ nt
  rw [total,norm_mul,norm_mul,unit,one_mul,gauss]
  calc
    _ ≤ q^α*((K:ℝ)*q^(3/2:ℝ)) := mul_le_mul_of_nonneg_left bound (Real.rpow_nonneg qp.le _)
    _ = (K:ℝ)*q^(α+3/2) := by rw [Real.rpow_add qp];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg qp.le _)

theorem quadricOdd_geometricLevelSum (N : ℕ) : ∃ (A : ℝ) (p : ℕ),0 < A ∧
    ∀ (k : Type) [Field k] [Fintype k],p < ringChar k →
    ∀ (F : Poly k (N+3)) (M : Mat k N),M.IsSymm → Odd M.rank →
    ∀ (B : Fin N → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → ∀ (c : Poly k 3),c.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun u ↦ eval u c) x t) →
    ∀ (Q : Poly k 3),Q.IsHomogeneous 2 → ∀ (g h : Vec (Alg k) 3),g 0=0 → eval g (geometric Q)=0 →
    eval (h+g) (geometric Q)≠eval h (geometric Q) →
    ∀ (σ : k),σ≠0 → ∀ (v : Vec k N) (l : Vec k 3) (u d μ : k),
    (∀ t : Vec k 3,v+σ • quadricZeroCentreOutputs B t∈M.mulVecLin.range ↔ eval t Q=μ) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    ‖∑ t : Vec k 3,if t 0≠0 ∧ (t 0+u≠0 ∧ t 0+d≠0) then quadricCentredRay F ψ σ v l t else 0‖≤
      A*residueSize k^((N:ℝ)-M.rank/2+3/2) := by
  obtain ⟨A,p,pos,rows⟩ := quadricOdd_geometricLevelSum_onRegularNormals N
  refine ⟨A,p,pos,?_⟩
  intro k _ _ char F M sym rank B bh C ch model Q qh g h hg iso smooth σ ns v l u d μ compatible ψ nt
  exact rows k char F M sym rank B bh C ch model Q qh g h hg iso smooth σ ns v l u d μ
    (fun t _ ↦ compatible t) ψ nt

end DimensionGrowth
