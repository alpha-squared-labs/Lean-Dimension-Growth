/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayScalarTransform
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! On a punctured singular ray a surviving tangent sum forces the affine
twist to vanish on the radical. A nonzero quadratic twist on that radical
leaves at most two scales for each fixed scalar and ratio. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Finset Module
open scoped Classical
namespace DimensionGrowth.Pencil
variable {k : Type} [Field k] {m : ℕ}

/-- Restriction of an original tangent frequency to the radical of the member. -/
def radicalRestriction (A : Mat k m) : Vec k m →ₗ[k] Dual k A.mulVecLin.ker :=
  A.mulVecLin.ker.subtype.dualMap.comp (dotProductEquiv k (Fin m)).toLinearMap

variable [Fintype k]

theorem rayTangent_compatible (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (P : Pencil k m) {F : Poly k (m+2)} (model : ∀ x u,eval (Fin.append x u) F =
      quad (P.matrix u) x + dot (fun i ↦ eval u (P.b i)) x + eval u P.C)
    (q : Vec k 2) (σ t : k) (v : Vec k m) (l : Vec k 2) (live : rayTangentSum ψ F q σ t v l≠0) :
    (σ*t^2) • radicalRestriction (P.matrix q) (fun i ↦ eval q (P.b i))+
      radicalRestriction (P.matrix q) v=0 := by
  rw [←map_smul,←map_add]
  ext w
  by_contra bad
  exact live (rayTangent_offRadical ψ nt odd P model q σ t v l ⟨w.val,w.property,bad⟩)

private theorem twoScales {V : Type} [AddCommGroup V] [Module k V] (a b : V) (hb : b≠0) (σ : k) (nz : σ≠0) :
    (univ.filter fun t : k ↦ (σ*t^2) • b+a=0).card≤2 := by
  let S := univ.filter fun t : k ↦ (σ*t^2) • b+a=0
  by_cases present : S.Nonempty
  · obtain ⟨t,ht⟩ := present
    have sub : S⊆{t,-t} := by
      intro u hu
      have same : (σ*u^2) • b+a=(σ*t^2) • b+a := (mem_filter.mp hu).2.trans (mem_filter.mp ht).2.symm
      have sqs := mul_left_cancel₀ nz (smul_left_injective k hb (add_right_cancel same))
      simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp sqs)
    exact (card_le_card sub).trans (card_le_two)
  · change S.card≤2
    simp [not_nonempty_iff_eq_empty.mp present]

/-- At a fixed nonzero U, count the scales on each ratio fibre before
summing ratios. If the quadratic coefficient survives on the radical,
each fibre has at most two scales. -/
theorem fixedRay_countBound (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (F : Poly k (m+2)) (P : Pencil k m) (model : ∀ x u,eval (Fin.append x u) F =
      quad (P.matrix u) x + dot (fun i ↦ eval u (P.b i)) x + eval u P.C)
    (q : Vec k 2) (h w : Vec k (m+2)) {u : k} (nu : u≠0) :
    let Q := residueSize k
    let B := radicalRestriction (P.matrix q) (fun i ↦ eval q (P.b i))
    let G := Q^((m:ℝ)-(P.matrix q).rank/2)
    ‖fixedRaySum ψ F P q h w u‖≤Q*(Q*G) ∧ (B≠0 → ‖fixedRaySum ψ F P q h w u‖≤Q*(2*G)) := by
  intro Q B G
  let f := w+u • gradientAt F h
  let σ := fun r : k ↦ u/(r*(1-r))
  let T (r t : k) := rayTangentSum ψ F q (σ r) t (front (n:=2) f) (back (m:=m) f)
  let K (r t : k) := r≠0 ∧ r≠1 ∧ t≠0 ∧ rayEndpointPair P (back (m:=m) h) r (t • q)
  let W (r t : k) : ℂ := if K r t then ψ (u*(1-2*r)*eval h F-r*dot w h)*T r t else 0
  have nn : 0≤G := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have unit (r : k) (hr : r≠0 ∧ r≠1) : σ r≠0 := div_ne_zero nu (mul_ne_zero hr.1 (sub_ne_zero.mpr hr.2.symm))
  have each (r t : k) : ‖W r t‖≤G := by
    by_cases on : K r t
    · rw [show W r t=_ from ite_eq_left on,norm_mul,AddChar.norm_apply,one_mul]
      exact rayTangent_norm_le ψ nt odd P model q (mul_ne_zero (unit r ⟨on.1,on.2.1⟩) on.2.2.1) _ _
    · simpa [W,on] using nn
  have total (C : ℝ) (row : ∀ r, ‖∑ t,W r t‖≤C) : ‖fixedRaySum ψ F P q h w u‖≤Q*C := by
    change ‖∑ r,∑ t,W r t‖≤Q*C
    exact (norm_sum_le ..).trans ((sum_le_sum (fun r _ ↦ row r)).trans_eq (by simp [Q,residueSize]))
  refine ⟨total _ (fun r ↦ (norm_sum_le ..).trans ((sum_le_sum (fun t _ ↦ each r t)).trans_eq
    (by simp [Q,residueSize]))),?_⟩
  intro nonzero
  apply total
  intro r
  by_cases good : r≠0 ∧ r≠1
  · let a := radicalRestriction (P.matrix q) (front (n:=2) f)
    let S := univ.filter fun t : k ↦ (σ r*t^2) • B+a=0
    have vanish (t : k) (miss : t∉S) : W r t=0 := by
      by_cases on : K r t
      · have dead : T r t=0 := by
          by_contra live
          exact miss (mem_filter.mpr ⟨mem_univ _,rayTangent_compatible ψ nt odd P model q (σ r) t _ _ live⟩)
        simp [W,on,dead]
      · simp [W,on]
    have trunc : ∑ t,W r t=∑ t ∈ S,W r t :=
      (sum_subset (subset_univ S) (fun t _ mt ↦ vanish t mt)).symm
    rw [trunc]
    apply (norm_sum_le ..).trans
    have count : (S.card:ℝ)≤2 := by exact_mod_cast twoScales a B nonzero (σ r) (unit r good)
    exact (sum_le_sum (fun t _ ↦ each r t)).trans (by simpa using mul_le_mul_of_nonneg_right count nn)
  · have dead (t : k) : W r t=0 := ite_eq_right (fun on ↦ good ⟨on.1,on.2.1⟩)
    simpa only [dead,sum_const_zero,norm_zero] using (mul_nonneg (by norm_num : (0:ℝ)≤2) nn)

end DimensionGrowth.Pencil
