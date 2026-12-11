/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricVertexZeroFreeSum

/-! The sum over the original zero-centre scale in tangent dimension five.
A bounded number of top-weight scalar terms fit below the middle row. -/
public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.QuadricVertexZero
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {n : ℕ}

theorem freePiece_fiveScales (T : (Vec k 5 × (k × Vec k 3)) ≃ₗ[k] Vec k n)
    (Y : Dual k (Vec k n)) (marked : ∀ a y z,Y (T (a,y,z))=y) (F : Poly k n) (hom : F.IsHomogeneous 3)
    (C : Poly k 3) (boundary : ∀ a z,eval (T (a,0,z)) F=eval z C) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h w : Vec k n) (A K : ℝ) (pa : 0≤A) (pk : 0≤K) (S : Set k) (cnt : CardBound S K)
    (each : ∀ u,scaleTerm ψ F Y h w u≠0 →
      let E := ‖extensionSum (ratioPhase C u) (Algebra.ofId k (Alg k)) ψ
        (Fin.snoc (planeBaseZeroSpatial T (w+u • gradientAt F h)) (2*u*eval h F+dot w h))‖
      E≤A*residueSize k^3 ∧ (u∉S → E≤A*residueSize k^(5/2:ℝ))) :
    ‖freePiece ψ F T Y h w‖≤(A+K*A)*residueSize k^(13/2:ℝ) := by
  let q := residueSize k
  have pq : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1≤q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  by_cases dead : planeBaseZeroFree T (gradientAt F h)=0
  swap
  · rw [freePiece,ite_eq_right dead,norm_zero]
    exact mul_nonneg (add_nonneg pa (mul_nonneg pk pa)) (Real.rpow_nonneg pq.le _)
  rw [freePiece,ite_eq_left dead,partition_scales]
  let bad := cnt.1.toFinset
  have card : (bad.card:ℝ)≤K := by simpa only [bad,←Set.ncard_eq_toFinset_card] using cnt.2
  have term (u : k) : ‖scaleTerm ψ F Y h w u‖≤q^3*(A*q^(5/2:ℝ))+(if u∈bad then A*q^6 else 0) := by
    have nn : 0≤q^3*(A*q^(5/2:ℝ)) := mul_nonneg (pow_nonneg pq.le _) (mul_nonneg pa (Real.rpow_nonneg pq.le _))
    by_cases live : scaleTerm ψ F Y h w u≠0
    swap
    · rw [not_ne_iff.mp live,norm_zero];split <;> positivity
    rw [(scaleTerm_factor T Y marked F hom C boundary ψ nt h w u (by decide) live).2.2.2]
    by_cases hit : u∈bad
    · rw [ite_eq_left hit]
      exact (mul_le_mul_of_nonneg_left (each u live).1 (pow_nonneg pq.le 3)).trans
        ((show q^3*(A*q^3)=A*q^6 by ring).le.trans (le_add_of_nonneg_left nn))
    rw [ite_eq_right hit,add_zero]
    exact mul_le_mul_of_nonneg_left ((each u live).2 (fun hu ↦ hit (cnt.1.mem_toFinset.mpr hu))) (pow_nonneg pq.le 3)
  apply (norm_sum_le ..).trans ((sum_le_sum fun u _ ↦ term u).trans ?_)
  rw [sum_add_distrib,sum_const,card_univ,←sum_filter,sum_const,filter_mem_eq_inter,univ_inter,nsmul_eq_mul,nsmul_eq_mul]
  have eql : q*(q^3*(A*q^(5/2:ℝ)))=A*q^(13/2:ℝ) := by
    rw [show (13/2:ℝ)=1+3+5/2 by norm_num,Real.rpow_add pq,Real.rpow_add pq,Real.rpow_one,show (3:ℝ)=((3:ℕ):ℝ) from rfl,Real.rpow_natCast];ring
  have le : q^6≤q^(13/2:ℝ) := by
    rw [←Real.rpow_natCast q 6];exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  change q*(q^3*(A*q^(5/2:ℝ)))+(bad.card:ℝ)*(A*q^6)≤(A+K*A)*q^(13/2:ℝ)
  rw [eql,add_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right card (mul_nonneg pa (pow_nonneg pq.le _))).trans
    (by simpa only [←mul_assoc] using mul_le_mul_of_nonneg_left le (mul_nonneg pk pa)))

end DimensionGrowth.QuadricVertexZero
