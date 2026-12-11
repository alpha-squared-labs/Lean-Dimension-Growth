/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayTangentSum
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilCommonRadical
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourier
import all DimensionGrowth.Proofs.Fourier.ScalarDilation.CenteredScalarPieces

/-! The one-scalar estimate on the endpoint open in the count for pencils regular modulo the
common radical. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] [Fintype k] {N : ℕ}

/-- The nondegenerate quotient of the pencil at t and nonzero output on the
common radical are precisely the two conditions on this endpoint. -/
@[expose] def regularRadicalMask (P : Pencil k N) : Set (Vec k (N+2)) :=
  {x | let t := back (m:=N) (n:=2) x
       (P.matrix t).mulVecLin.ker = P.commonRadical ∧
       ∃ a ∈ P.commonRadical, dot (fun i ↦ eval t (P.b i)) a ≠ 0}

private theorem radicalSlice (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (P : Pencil k N) {F : Poly k (N+2)}
    (model : ∀ x t, eval (Fin.append x t) F = quad (P.matrix t) x +
      dot (fun i ↦ eval t (P.b i)) x + eval t P.C)
    (t : Vec k 2) (v : Vec k N) (w : Vec k 2)
    (active : ∃ a, (P.matrix t) *ᵥ a = 0 ∧ dot (fun i ↦ eval t (P.b i)) a ≠ 0) :
    ‖∑ σ : k, if σ = 0 then 0 else rayTangentSum ψ F t σ 1 v w‖ ≤
      residueSize k^((N:ℝ)-(P.matrix t).rank/2) := by
  classical
  obtain ⟨a,kernel,nonzero⟩ := active
  let H := dot (fun i ↦ eval t (P.b i)) a
  let σ₀ := -dot v a / H
  rw [Finset.sum_eq_single σ₀]
  · by_cases zero : σ₀ = 0
    · simp only [zero,ite_true,norm_zero]
      exact Real.rpow_nonneg (show 0 ≤ residueSize k from Nat.cast_nonneg _) _
    · simp only [zero,ite_false]
      exact rayTangent_norm_le ψ nt odd P model t (by simpa using zero : σ₀*1≠0) v w
  · intro σ _ different
    by_cases zero : σ = 0
    · simp [zero]
    simp only [zero,ite_false]
    apply rayTangent_offRadical ψ nt odd P model
    refine ⟨a,kernel,?_⟩
    have asDot (x y : Vec k N) : dot x y = x ⬝ᵥ y := rfl
    simp only [one_pow,mul_one,asDot,add_dotProduct,smul_dotProduct,smul_eq_mul]
    intro van
    apply different
    apply (eq_div_iff nonzero).mpr
    exact eq_neg_of_add_eq_zero_left van
  · simp

/-- With `N` tangent and two normal coordinates, each normal slice on `regularRadicalMask P`
admits at most one nonzero scalar. If the regular quotient has rank `m`, the original centered
transform is bounded by `q^(N+1-m/2)` at every frequency. -/
theorem regularRadicalSingleTransform (P : Pencil k N) {m : ℕ}
    (width : m + finrank k P.commonRadical = N) (F : Poly k (N+2))
    (model : ∀ x t, eval (Fin.append x t) F = quad (P.matrix t) x +
      dot (fun i ↦ eval t (P.b i)) x + eval t P.C)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (l : Vec k (N+2)) :
    ‖singleFT ψ (centered F (regularRadicalMask P)) l‖ ≤
      residueSize k^((N:ℝ)+1-m/2) := by
  classical
  let q := residueSize k
  have pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let v := front (m:=N) (n:=2) l
  let w := back (m:=N) (n:=2) l
  have freq (x : Vec k N) (t : Vec k 2) : dot l (Fin.append x t) = dot v x + dot w t := by
    simp [v,w,dot,Fin.sum_univ_add,front,back]
  have mem (x : Vec k N) (t : Vec k 2) :
      Fin.append x t ∈ regularRadicalMask P ↔ (P.matrix t).mulVecLin.ker = P.commonRadical ∧
        ∃ a ∈ P.commonRadical, dot (fun i ↦ eval t (P.b i)) a ≠ 0 := by
    have tail : back (Fin.append x t) = t := funext (Fin.append_right x t)
    simp [regularRadicalMask,tail]
  unfold singleFT
  rw [← (Fin.appendEquiv (α:=k) N 2).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  apply (norm_sum_le ..).trans
  have each (t : Vec k 2) :
      ‖∑ x : Vec k N, centered F (regularRadicalMask P) (Fin.append x t) *
        ψ (dot l (Fin.append x t))‖ ≤ q⁻¹ * q^((N:ℝ)-m/2) := by
    by_cases keep : (P.matrix t).mulVecLin.ker = P.commonRadical ∧
        ∃ a ∈ P.commonRadical, dot (fun i ↦ eval t (P.b i)) a ≠ 0
    · obtain ⟨a,ha,hb⟩ := keep.2
      have ker : a ∈ (P.matrix t).mulVecLin.ker := keep.1.symm ▸ ha
      have rank := (P.matrix t).mulVecLin.finrank_range_add_finrank_ker
      rw [finrank_range_mulVecLin,keep.1,finrank_fin_fun] at rank
      have size : (P.matrix t).rank = m := Nat.add_right_cancel (rank.trans width.symm)
      have term (x : Vec k N) : centered F (regularRadicalMask P) (Fin.append x t) *
          ψ (dot l (Fin.append x t)) = (Fintype.card k : ℂ)⁻¹ * ∑ σ : k,
            if σ = 0 then 0 else ψ (σ * eval (Fin.append x t) F + dot v x + dot w t) := by
        rw [centered_point_scalars ψ nt F _ _ ((mem x t).mpr keep),mul_assoc,Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro σ _
        by_cases zero : σ=0 <;> simp [zero,freq,AddChar.map_add_eq_mul,mul_assoc]
      simp_rw [term]
      rw [← Finset.mul_sum,Finset.sum_comm,norm_mul,norm_inv,Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr pos.le)
      have split (σ : k) : (∑ x : Vec k N, if σ = 0 then (0:ℂ) else
          ψ (σ * eval (Fin.append x t) F + dot v x + dot w t)) =
          if σ=0 then 0 else rayTangentSum ψ F t σ 1 v w := by
        by_cases zero : σ=0 <;> simp [zero,rayTangentSum]
      simp_rw [split]
      simpa only [size] using radicalSlice ψ nt odd P model t v w ⟨a,ker,hb⟩
    · have off (x : Vec k N) : Fin.append x t ∉ regularRadicalMask P := fun h ↦ keep ((mem x t).mp h)
      simpa only [centered,off,ite_false,zero_mul,Finset.sum_const_zero,norm_zero] using
        mul_nonneg (inv_nonneg.mpr pos.le) (Real.rpow_nonneg pos.le ((N:ℝ)-m/2))
  apply (Finset.sum_le_sum fun t _ ↦ each t).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Vec,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  change q^2 * (q⁻¹*q^((N:ℝ)-m/2)) = _
  rw [show (N:ℝ)+1-m/2 = 1+((N:ℝ)-m/2) by ring,Real.rpow_add pos,Real.rpow_one]
  field_simp

/-- Pull the endpoint open back through the actual quotient. The Fourier
frequency must annihilate the original vertex, and every free vertex
coordinate contributes one factor of q. -/
theorem regularRadicalSingleTransform_pullback {n m : ℕ} (P : Pencil k N)
    (width : m + finrank k P.commonRadical = N) (F : Poly k (N+2))
    (model : ∀ x t, eval (Fin.append x t) F = quad (P.matrix t) x +
      dot (fun i ↦ eval t (P.b i)) x + eval t P.C)
    (L : Vec k n →ₗ[k] Vec k (N+2)) (J : Vec k (N+2) →ₗ[k] Vec k n)
    (split : ∀ y, L (J y) = y) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (l : Vec k n) :
    let T := singleFT ψ (centered (linearPullback L F) (L ⁻¹' regularRadicalMask P)) l
    (¬ (∀ a ∈ L.ker, dot l a = 0) → T = 0) ∧
      ‖T‖ ≤ residueSize k^((n-(N+2):ℕ) + ((N:ℝ)+1-m/2)) := by
  classical
  intro T
  let S := regularRadicalMask P
  have pull : centered (linearPullback L F) (L ⁻¹' S) = centered F S ∘ L := by
    funext x
    by_cases on : L x ∈ S <;> by_cases van : eval (L x) F = 0 <;>
      simp [Function.comp_apply,centered,Set.mem_preimage,eval_linearPullback L x F,on,van]
  have lift := singleFT_surjectivePullback ψ nt L J split (centered F S) l
  have ann := quotientFourierFrequency_iff L J split l
  have zero (outside : ¬ (∀ a ∈ L.ker, dot l a = 0)) : T = 0 := by
    change singleFT ψ (centered (linearPullback L F) (L ⁻¹' S)) l = 0
    rw [pull]
    exact lift.2 fun same ↦ outside (ann.mp same)
  refine ⟨zero,?_⟩
  have pos : 0 < residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  by_cases on : ∀ a ∈ L.ker, dot l a = 0
  · have rank := L.finrank_range_add_finrank_ker
    have sur : Function.Surjective L := fun y ↦ ⟨J y,split y⟩
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
    have dim : finrank k L.ker = n-(N+2) := by omega
    change ‖singleFT ψ (centered (linearPullback L F) (L ⁻¹' S)) l‖ ≤ _
    rw [pull,lift.1 (ann.mpr on),norm_mul,norm_pow,Complex.norm_natCast,dim,
      Real.rpow_add pos,Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left
      (P.regularRadicalSingleTransform width F model ψ nt odd (quotientFourierFrequency J l))
      (pow_nonneg pos.le _)
  · rw [zero on,norm_zero]
    exact Real.rpow_nonneg pos.le _

end DimensionGrowth.Pencil
