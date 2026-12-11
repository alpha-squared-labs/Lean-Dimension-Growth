/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricNormalCubicLine
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricNormalProductLevels

/-! Average along a tangent line on a fixed nonzero radical level. The
linear exceptional set cuts a degree-two surface even when the two
defining linear forms become dependent on the exceptional hyperplane. -/
public noncomputable section
open Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.QuadricFourNormal
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]

theorem nonzero_level_sum (large : 3<ringChar k) (size : 6<Fintype.card k)
    (C : Poly k 4) (hom : C.IsHomogeneous 3)
    (sq : Squarefree (geometric (linearPullback (flagTailLift (k:=k) (b:=3)) C)))
    (ℓ : Dual k (Vec k 4)) (c : k) (nc : c≠0) (H : k → ℂ) (K : ℝ) (nn : 0≤K) (amp : ∀ y,‖H y‖≤K)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (σ : k) (ns : σ≠0) (l : Vec k 4) :
    ‖∑ t : Vec k 4,if t 0*ℓ t=c then H (t 0)*ψ (σ*eval t C+dot l t) else 0‖ ≤
      6*K*residueSize k^2*Real.sqrt (residueSize k) := by
  obtain ⟨v,hv,lv,reg⟩ := normal_cubic_direction C hom sq large size ℓ
  let Y : Dual k (Vec k 4) := LinearMap.proj 0
  let g := derivativeAt C v
  let T := univ.filter fun t : Vec k 4 ↦ t 0*ℓ t=c
  let D := T.filter fun t ↦ eval v C=0 ∧ g t=0
  let q := residueSize k
  let f (t : Vec k 4) := if t 0*ℓ t=c then H (t 0)*ψ (σ*eval t C+dot l t) else 0
  let P (t : Vec k 4) := ∑ s : k,ψ (σ*eval (t+s • v) C+dot l (t+s • v))
  have sizeT : (T.card:ℝ)≤2*q^3 := by
    have raw := product_level (d:=3) Y ℓ nc
    rw [show {t | Y t*ℓ t=c}=(T : Set _) from Set.ext (fun t ↦ by simp [T,Y]),Set.ncard_coe_finset] at raw
    change (T.card:ℝ)≤2*(Fintype.card k:ℝ)^3
    exact_mod_cast raw
  have sizeD : (D.card:ℝ)≤2*q^2 := by
    by_cases zero : eval v C=0
    · have raw := product_level_cut Y ℓ g (reg.resolve_left (not_ne_iff.mpr zero)) nc
      rw [show {t | Y t*ℓ t=c ∧ g t=0}=(D : Set _) from Set.ext (fun t ↦ by simp [D,T,Y,zero]),Set.ncard_coe_finset] at raw
      change (D.card:ℝ)≤2*(Fintype.card k:ℝ)^2
      exact_mod_cast raw
    · simp [D,zero,q,residueSize]
  have avg : ((Fintype.card k:ℂ)*(∑ t : Vec k 4,f t))=∑ t∈T,H (t 0)*P t := by
    calc
      _ = ∑ _s : k,∑ t : Vec k 4,f t := by simp
      _ = ∑ s : k,∑ t : Vec k 4,f (t+s • v) := sum_congr rfl fun s _ ↦ (Equiv.sum_comp (Equiv.addRight (s • v)) f).symm
      _ = _ := by
        rw [sum_comm,show T=_ from rfl,sum_filter]
        refine sum_congr rfl fun t _ ↦ ?_
        simp only [f,Pi.add_apply,Pi.smul_apply,hv,smul_zero,add_zero,map_add,map_smul,lv,P,mul_sum]
        split_ifs <;> simp_all only [sum_const_zero]
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1≤q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have cap (t) (ht : t∈T) : ‖H (t 0)*P t‖ ≤ K*(2*Real.sqrt q)+(if t∈D then K*q else 0) := by
    rw [norm_mul]
    by_cases bad : t∈D
    · have trivial : ‖P t‖≤q := (norm_sum_le ..).trans_eq (by simp [AddChar.norm_apply,q,residueSize])
      rw [ite_eq_left bad]
      exact (mul_le_mul (amp _) trivial (norm_nonneg _) nn).trans (le_add_of_nonneg_left (by positivity))
    · have good : eval v C≠0 ∨ g t≠0 := by
        by_cases z : eval v C=0
        · exact Or.inr (fun eq ↦ bad (mem_filter.mpr ⟨ht,z,eq⟩))
        · exact Or.inl z
      rw [ite_eq_right bad,add_zero]
      exact mul_le_mul (amp _) (normal_cubic_line hom large ψ nt σ ns l v t good) (norm_nonneg _) nn
  have hnorm := congrArg norm avg
  rw [norm_mul,Complex.norm_natCast] at hnorm
  have subset : D⊆T := filter_subset ..
  have counted : ∑ t∈T,(if t∈D then K*q else 0)=D.card*(K*q) := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr subset,sum_const,nsmul_eq_mul]
  have lim := ((norm_sum_le ..).trans (sum_le_sum cap))
  rw [sum_add_distrib,counted,sum_const,nsmul_eq_mul] at lim
  apply le_of_mul_le_mul_left (a:=q) _ qp
  change q*‖∑ t : Vec k 4,f t‖≤_
  calc
    _ ≤ T.card*(K*(2*Real.sqrt q))+D.card*(K*q) := hnorm.le.trans lim
    _ ≤ (2*q^3)*(K*(2*Real.sqrt q))+(2*q^2)*(K*q) := add_le_add
      (mul_le_mul_of_nonneg_right sizeT (by positivity)) (mul_le_mul_of_nonneg_right sizeD (by positivity))
    _ ≤ _ := by
      have root : 1≤Real.sqrt q := (Real.one_le_sqrt).mpr one
      nlinarith [mul_nonneg (mul_nonneg (pow_nonneg qp.le 3) nn) (sub_nonneg.mpr root)]

end DimensionGrowth.QuadricFourNormal
