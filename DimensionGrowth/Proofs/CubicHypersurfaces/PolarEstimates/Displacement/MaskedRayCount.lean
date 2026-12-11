/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayScalars
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayScalarFibres
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayCompatibleScales
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayScalarFibres

/-! Orthogonality and the rank bound along an actual deleted ray,
before one sums over the possible scales U. -/
public noncomputable section
open Matrix MvPolynomial Finset Submodule
open scoped Classical
open DimensionGrowth.Pencil
namespace DimensionGrowth.MaskedRay
variable {k : Type} [Field k] [Fintype k] {N : ℕ}

theorem fixedDeletedRay_count (M : EndpointOpen k) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (F : Poly k (N+2)) (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (q : Vec k 2) (h w : Vec k (N+2)) {u : k} (nu : u≠0) :
    let Q := residueSize k
    let B := radicalRestriction (P.matrix q) (fun i ↦ eval q (P.b i))
    let G := Q^((N:ℝ)-(P.matrix q).rank/2)
    ‖fixedDeletedRay ψ F M q h w u‖≤Q*(Q*G) ∧ (B≠0 → ‖fixedDeletedRay ψ F M q h w u‖≤Q*(2*G)) := by
  intro Q B G
  let f := w+u • gradientAt F h
  let p := back (m:=N) (n:=2) h
  let v := front (n:=2) f
  let l := back (m:=N) (n:=2) f
  let A := radicalRestriction (P.matrix q) v
  let σ (r : k) := u/(r*(1-r))
  let K (r t : k) := r≠0 ∧ r≠1 ∧ t≠0 ∧ rayEnds M p r (t • q)
  let W (r t : k) := if K r t then ψ (u*(1-2*r)*eval h F-r*dot w h)*rayTangentSum ψ F q (σ r) t v l else 0
  have nn : 0≤G := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have unit (r : k) (hr : r≠0 ∧ r≠1) : σ r≠0 := div_ne_zero nu (mul_ne_zero hr.1 (sub_ne_zero.mpr hr.2.symm))
  have each (r t : k) : ‖W r t‖≤G := by
    by_cases on : K r t
    · rw [show W r t=_ from ite_eq_left on,norm_mul,AddChar.norm_apply,one_mul]
      exact rayTangent_norm_le ψ nt odd P model q (mul_ne_zero (unit r ⟨on.1,on.2.1⟩) on.2.2.1) _ _
    · simpa [W,on] using nn
  have total (C : ℝ) (row : ∀ r, ‖∑ t,W r t‖≤C) : ‖fixedDeletedRay ψ F M q h w u‖≤Q*C := by
    change ‖∑ r,∑ t,W r t‖≤Q*C
    exact (norm_sum_le ..).trans ((sum_le_sum (fun r _ ↦ row r)).trans_eq (by simp [Q,residueSize]))
  refine ⟨total _ (fun r ↦ (norm_sum_le ..).trans ((sum_le_sum (fun t _ ↦ each r t)).trans_eq
    (by simp [Q,residueSize]))),?_⟩
  intro nb
  apply total
  intro r
  by_cases good : r≠0 ∧ r≠1
  · let S := univ.filter fun t : k ↦ (σ r*t^2) • B+A=0
    have vanish (t : k) (miss : t∉S) : W r t=0 := by
      by_cases on : K r t
      · apply (ite_eq_left on).trans
        apply mul_eq_zero_of_right
        by_contra live
        exact miss (mem_filter.mpr ⟨mem_univ _,rayTangent_compatible ψ nt odd P model q (σ r) t v l live⟩)
      · exact ite_eq_right on
    rw [←sum_subset (subset_univ S) (fun t _ miss ↦ vanish t miss)]
    have count : (S.card:ℝ)≤2 := by exact_mod_cast twoScales A B nb (σ r) (unit r good)
    exact (norm_sum_le ..).trans ((sum_le_sum fun t _ ↦ each r t).trans
      (by simpa using mul_le_mul_of_nonneg_right count nn))
  · have dead (t : k) : W r t=0 := ite_eq_right (fun on ↦ good ⟨on.1,on.2.1⟩)
    simpa only [dead,sum_const_zero,norm_zero] using (mul_nonneg (by norm_num : (0:ℝ)≤2) nn)

theorem fixedDeletedRay_frequency (M : EndpointOpen k) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (F : Poly k (N+2)) (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (q : Vec k 2) (h w : Vec k (N+2)) (u : k) (live : fixedDeletedRay ψ F M q h w u≠0) :
    front (n:=2) w+u • front (n:=2) (gradientAt F h) ∈ rayFrequencySpace P q := by
  let A := P.matrix q
  let b := fun i ↦ eval q (P.b i)
  let v := front (n:=2) (w+u • gradientAt F h)
  have sym : A.IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  by_contra out
  apply live
  unfold fixedDeletedRay
  apply sum_eq_zero;intro r _
  apply sum_eq_zero;intro t _
  split_ifs
  · apply mul_eq_zero_of_right
    by_contra active
    let c := u/(r*(1-r))*t^2
    have eq := rayTangent_compatible ψ nt odd P model q (u/(r*(1-r))) t v _ active
    change c • radicalRestriction A b+radicalRestriction A v=0 at eq
    rw [←map_smul,←map_add] at eq
    have mem := (radicalRestriction_zero_iff A sym _).mp eq
    have cb : c • b∈rayFrequencySpace P q := mem_sup_right (smul_mem _ c (mem_span_singleton_self b))
    have both : c • b+v∈rayFrequencySpace P q := mem_sup_left mem
    exact out (show v∈rayFrequencySpace P q by simpa using (rayFrequencySpace P q).sub_mem both cb)
  · rfl

theorem deletedOneRay_countBounds [NeZero (2:k)] [NeZero (3:k)] (M : EndpointOpen k) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (F : Poly k (N+2)) (hom : F.IsHomogeneous 3) (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (γ : Point k 2) (h w : Vec k (N+2)) :
    let Q := residueSize k
    let G := Q^((N:ℝ)-(P.matrix γ.rep).rank/2)
    ‖deletedOneRay ψ F M γ h w‖≤Q*G ∧ (radicalRestriction (P.matrix γ.rep) (fun i ↦ eval γ.rep (P.b i))≠0 →
      ‖deletedOneRay ψ F M γ h w‖≤2*G) := by
  intro Q G
  have qp : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have nn : 0≤G := Real.rpow_nonneg qp.le _
  have norm (C : ℝ) (nc : 0≤C) (bd : ∀ u : k,u≠0 → ‖fixedDeletedRay ψ F M γ.rep h w u‖≤Q*C) :
      ‖deletedOneRay ψ F M γ h w‖≤C := by
    rw [deletedOneRay_eq_fixed ψ F hom M γ h w,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (sq_nonneg _)).trans
    have each (u : k) : ‖(if u=0 then 0 else fixedDeletedRay ψ F M γ.rep h w u)‖≤Q*C := by
      by_cases zero : u=0
      · simpa [zero] using mul_nonneg qp.le nc
      · exact (ite_eq_right zero) ▸ bd u zero
    apply (mul_le_mul_of_nonneg_left (sum_le_sum fun u _ ↦ each u) (sq_nonneg _)).trans_eq
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change Q⁻¹^2*(Q*(Q*C))=C
    field_simp
  have cap (u : k) (nz : u≠0) := fixedDeletedRay_count M ψ nt odd F P model γ.rep h w nz
  exact ⟨norm _ (mul_nonneg qp.le nn) (fun u nz ↦ (cap u nz).1),
    fun nb ↦ norm _ (by linarith) (fun u nz ↦ (cap u nz).2 nb)⟩

end DimensionGrowth.MaskedRay
