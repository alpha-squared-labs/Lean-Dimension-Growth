/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalOddCone
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalStation
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricNormalNonzeroLevel

/-! Uniform centred fixed-pair bound on the residual rank-one mixed
model. The unique stationary product value selects the additive-line
estimate or the odd-rank scale estimate in the original finite field. -/
public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.QuadricFourNormal

theorem corank_one_centre (N : ℕ) : ∃ (A : ℝ) (p₀ : ℕ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k → ∀ (n : ℕ) (F : Poly k n)
    (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4) (M : Mat k N),M.IsSymm → Odd M.rank →
    ∀ (C : Poly k 4),C.IsHomogeneous 3 → Squarefree (geometric (linearPullback (flagTailLift (k:=k) (b:=3)) C)) →
    ∀ (u : Vec k N) (g : Dual k (Vec k N)) (ℓ : Dual k (Vec k 4)),g.ker=M.mulVecLin.range → g u=1 → ℓ≠0 →
    (∀ x t,eval (L.symm (x,t)) F=t 0*quad M x+t 0*dot x (ℓ t • u)+eval t C) →
    ∀ (σ : k),σ≠0 → ∀ (a b : k) (v : Vec k N) (l : Vec k 4) (ψ : AddChar k ℂ),ψ≠1 →
    ‖∑ t : Vec k 4,if t 0≠0 ∧ (t 0+a≠0 ∧ t 0+b≠0) then
      ∑ x : Vec k N,ψ (σ*eval (L.symm (x,t)) F+dot v x+dot l t) else 0‖
      ≤A*residueSize k^((N:ℝ)-M.rank/2+5/2) := by
  obtain ⟨A,p,pos,cone⟩ := odd_zero_level N
  refine ⟨max A 6,max p 6,pos.trans_le (le_max_left ..),?_⟩
  intro k _ _ _ _ char n F L M sym odd C hom sq u g ℓ ker gu nℓ model σ ns a b v l ψ nt
  let q := residueSize k
  let α := (N:ℝ)-M.rank/2
  let c := -(g v)/σ
  let mask (y : k) := y≠0 ∧ (y+a≠0 ∧ y+b≠0)
  let S (t : Vec k 4) := ∑ x : Vec k N,ψ (σ*eval (L.symm (x,t)) F+dot v x+dot l t)
  have char6 : 6<ringChar k := by omega
  have oddChar : ringChar k≠2 := by omega
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have primal (t : Vec k 4) (ny : t 0≠0) (off : t 0*ℓ t≠c) : S t=0 := by
    have miss := mt (station_level g ker u gu v σ ns (t 0*ℓ t)).mp off
    have dead := (scalarGauss_station ψ nt oddChar M sym _ (mul_ne_zero ns ny) _).2 miss
    rw [show S t=_ from centred_factor F L M C u ℓ model t σ v l ψ,dead,zero_mul]
  change ‖∑ t,if mask (t 0) then S t else 0‖≤_
  by_cases zero : c=0
  · have form (x t) (ht : ℓ t=0) : eval (L.symm (x,t)) F=t 0*quad M x+eval t C := by
      rw [model,ht,zero_smul,show dot x (0 : Vec k N)=0 from dotProduct_zero _,mul_zero,add_zero]
    have bound := cone k ((le_max_left ..).trans_lt char) n F L M sym odd C hom ℓ nℓ form σ ns a b v l ψ nt
    apply le_trans _ (bound.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg qp.le _)))
    apply le_of_eq
    apply congrArg norm
    refine sum_congr rfl fun t _ ↦ ?_
    by_cases hit : mask (t 0)
    · by_cases z : ℓ t=0
      · simp [hit,hit.1,hit.2,z,S]
      · have off : t 0*ℓ t≠c := zero ▸ mul_ne_zero hit.1 z
        simp [hit,z,primal t hit.1 off]
    · have no : ¬((t 0≠0 ∧ ℓ t=0) ∧ t 0+a≠0 ∧ t 0+b≠0) := fun h ↦ hit ⟨h.1.1,h.2⟩
      simp [hit,no]
  let H (y : k) := if mask y then scalarGauss ψ M (σ*y) (v+(σ*c) • u) else 0
  have ht (y : k) : ‖H y‖≤q^α := by
    by_cases yes : mask y
    · simpa only [H,ite_eq_left yes] using (scalarGauss_station ψ nt oddChar M sym _ (mul_ne_zero ns yes.1) (v+(σ*c) • u)).1
    · simpa only [H,ite_eq_right yes,norm_zero] using Real.rpow_nonneg qp.le α
  have size := char6.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have bound := nonzero_level_sum (by omega) size C hom sq ℓ c zero H (q^α) (Real.rpow_nonneg qp.le _) ht ψ nt σ ns l
  have eq (t) : (if mask (t 0) then S t else 0)=(if t 0*ℓ t=c then H (t 0)*ψ (σ*eval t C+dot l t) else 0) := by
    by_cases yes : mask (t 0)
    · by_cases on : t 0*ℓ t=c
      · simp only [yes,ite_true,H,on,show S t=_ from centred_factor F L M C u ℓ model t σ v l ψ]
      · simp [yes,on,primal t yes.1 on]
    · by_cases on : t 0*ℓ t=c <;> simp [H,yes,on]
  simp_rw [eq]
  apply bound.trans
  change 6*q^α*q^2*Real.sqrt q≤max A 6*q^(α+5/2)
  have pw : q^(α+5/2)=q^α*q^2*Real.sqrt q := by
    rw [show α+5/2=(α+2)+(1/2) by ring,Real.rpow_add qp (α+2) (1/2),Real.rpow_add qp α 2,
      Real.rpow_ofNat,Real.sqrt_eq_rpow]
  rw [pw]
  have inc := mul_le_mul_of_nonneg_right (le_max_right A 6) (mul_nonneg (mul_nonneg (Real.rpow_nonneg qp.le α)
    (sq_nonneg q)) (Real.sqrt_nonneg q))
  linarith only [inc]

end DimensionGrowth.QuadricFourNormal
