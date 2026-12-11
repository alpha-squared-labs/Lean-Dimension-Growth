/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroProjectiveRoots
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLineLinearTail

/-! Exact projective-ray decomposition of the original compatible
fixed-scalar sum, with the origin counted once for every root type. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {N : ℕ}

def quadricZeroRayOrigin (M : Mat k N) (B : Fin N → Poly k 3) (C : Vec k 3 → k)
    (d v : Vec k N) (p l : Vec k 3) (ψ : AddChar k ℂ) (u : k) : ℂ :=
  ∑ ρ ∈ quadricZeroCentreRatios k, ψ (quadricZeroCentrePairPhase M B C d v p l u ρ 0 0)

def quadricZeroRayFull (M : Mat k N) (B : Fin N → Poly k 3) (C : Vec k 3 → k)
    (d v : Vec k N) (p l : Vec k 3) (ψ : AddChar k ℂ) (u : k) (g : Vec k 2) : ℂ :=
  ∑ ρ ∈ quadricZeroCentreRatios k, ∑ a : k, ψ (quadricZeroCentrePairPhase M B C d v p l u ρ (a • g) 0)

theorem quadricZeroRay_origin_bound (M : Mat k N) (B : Fin N → Poly k 3) (C : Vec k 3 → k)
    (d v : Vec k N) (p l : Vec k 3) (ψ : AddChar k ℂ) (u : k) :
    ‖quadricZeroRayOrigin M B C d v p l ψ u‖ ≤ Fintype.card k := by
  apply (norm_sum_le ..).trans
  simpa using (show ((quadricZeroCentreRatios k).card:ℝ) ≤ (Fintype.card k:ℝ) by
    exact_mod_cast Finset.card_le_univ (quadricZeroCentreRatios k))

theorem quadricZeroCentre_fixedU_ray_sum [NeZero (2:k)]
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (C : Vec k 3 → k) (d v : Vec k N) (p l : Vec k 3) (hp : p 0≠0)
    (ψ : AddChar k ℂ) (nontriv : ψ≠1) (u : k) (unit : u≠0) (compat : v+u • quadricZeroCentreShift M B d p=0) :
    let Q := quadricZeroCentreRestriction B
    let point := quadricZeroRayOrigin M B C d v p l ψ u
    quadricZeroCentreFixedUSum M B C d v p l ψ u (quadricZeroCentreEndpointMask {t : Vec k 3 | t 0≠0} p) =
      ((Fintype.card k:ℂ)^N/(Fintype.card k:ℂ)^2)*
        (point+∑ γ ∈ quadricZeroCentreRays Q, (quadricZeroRayFull M B C d v p l ψ u γ.rep-point)) := by
  classical
  intro Q point
  let D := quadricZeroCentreRays Q
  let R := quadricZeroCentreRatios k
  let f (ρ : k) (z : Vec k 2) := ψ (quadricZeroCentrePairPhase M B C d v p l u ρ z 0)
  let keep := quadricZeroCentreEndpointMask {t : Vec k 3 | t 0≠0} p
  let T (ρ : k) := quadricZeroCentreBinarySlice Q v (quadricZeroCentreShift M B d p) u ρ
    (Function.Embedding.refl _) (keep ρ)
  let Z := Finset.univ.filter (fun z : Vec k 2 ↦ ∀ i, eval z (Q i)=0)
  have slice (ρ : k) (hρ : ρ∈R) : T ρ=Z := by
    ext z
    have ends := quadricZeroLine_yMask p hp ρ hρ z
    obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp hρ).2
    have nd : u/(ρ*(1-ρ))≠0 := div_ne_zero unit (mul_ne_zero n0 (sub_ne_zero.mpr n1.symm))
    change (z∈Finset.univ.filter (fun z : Vec k 2 ↦ keep ρ z ∧ v+u • quadricZeroCentreShift M B d p+
      (u/(ρ*(1-ρ))) • (fun i ↦ eval z (Q i))=0)) ↔ _
    change keep ρ z at ends
    simp only [Z,Finset.mem_filter,Finset.mem_univ,true_and,ends,compat,zero_add,smul_eq_zero,nd,false_or]
    exact ⟨fun h i ↦ congrFun h i,fun h ↦ funext h⟩
  have ray (ρ : k) (γ : Point k 2) :
      ∑ a ∈ Finset.univ.erase (0:k), f ρ (a • γ.rep)=(∑ a : k, f ρ (a • γ.rep))-f ρ 0 :=
    eq_sub_of_add_eq (by simp)
  rw [quadricZeroCentre_fixedU_orthogonality M sym B hom C d v p l ψ nontriv]
  congr 1
  change (∑ ρ ∈ R, ∑ z ∈ T ρ, f ρ z)=_
  calc
    _ = ∑ ρ ∈ R, (f ρ 0+∑ γ ∈ D, ((∑ a : k, f ρ (a • γ.rep))-f ρ 0)) := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      rw [slice ρ hρ,quadricZeroCentre_zeroFibre_rays Q (fun i ↦ homogeneous_linearPullback _ (hom i))]
      simp only [ray,D]
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_comm (s:=R) (t:=D)]
      congr 1
      apply Finset.sum_congr rfl
      intro γ _
      rw [Finset.sum_sub_distrib]
      rfl

theorem quadricZeroRay_full_explicit [NeZero (2:k)] (F : Poly k (N+3)) (cubic : F.IsHomogeneous 3)
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (C : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (d v : Vec k N) (p l : Vec k 3) (ψ : AddChar k ℂ) (u : k) (compat : v+u • quadricZeroCentreShift M B d p=0)
    (g : Vec k 2) (root : ∀ i, eval g (quadricZeroCentreRestriction B i)=0) :
    let h := Fin.append d p
    let w := Fin.append v l
    let q := quadricZeroLineDirection N g
    let A := dot w q+u*eval h (quadricZeroLineMixedPolynomial F q)
    let b := -(dot w h+2*u*eval h F)
    quadricZeroRayFull M B C d v p l ψ u g = ∑ ρ ∈ quadricZeroCentreRatios k, ∑ x : k,
      ψ (((u*eval q F)/(ρ*(1-ρ)))*x^3+A*x+b*ρ+u*eval h F) := by
  classical
  intro h w q A b
  apply Finset.sum_congr rfl
  intro ρ hρ
  obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp hρ).2
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg ψ
  have quad (i) : (quadricZeroCentreRestriction B i).IsHomogeneous 2 := homogeneous_linearPullback _ (hom i)
  have grad : (fun i ↦ eval (x • g) (quadricZeroCentreRestriction B i))=0 :=
    funext fun i ↦ by rw [(quad i).eval_smul,root,mul_zero]; rfl
  have residual := quadricZeroLine_phase_at_centre F M sym B hom C model d v p l g u ρ x n0 n1 compat grad
  simpa only [h,w,q,A,b,neg_mul,sub_eq_add_neg] using
    residual.trans (quadricZeroLine_original_pairPhase_explicit F cubic q h w u ρ x n0 n1)

end DimensionGrowth
