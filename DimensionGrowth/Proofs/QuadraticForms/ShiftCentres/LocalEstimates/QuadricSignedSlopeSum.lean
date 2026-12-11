/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSignedSurfaceTrace
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.SignedLaurentEndpointLine

/-! A uniform signed normal sum on a ternary level, using the smooth
last isotropic direction. The additive polynomial on the inverse graph
is arbitrary of bounded degree. -/
public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem quadricSignedLevelSum_of_slopes (D : ℕ) : ∃ (K : ℝ) (p : ℕ),0 < K ∧
    ∀ (k : Type) [Field k] [Fintype k],p < ringChar k →
    ∀ (Q : Poly k 3) (P : Poly k 4),P.totalDegree≤D → ∀ (u d μ : k) (κ δ : k → k),
    (univ.filter fun s ↦ δ s=0).card≤1 →
    (∀ y s w : k,eval ![y,s*y,w] Q=0 ↔ κ s*y^2+δ s*y*w=μ) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → ‖quadricSignedLevelSum Q P u d ψ‖≤K*residueSize k^(3/2:ℝ) := by
  obtain ⟨A,p,ap,curve⟩ := signedLaurent_endpointLine D
  let K := max A 2
  have kp : 0 < K := ap.trans_le (le_max_left ..)
  refine ⟨2*K,max p 2,by positivity,?_⟩
  intro k _ _ high Q P deg u d μ κ δ count compat ψ nt
  let q := residueSize k
  let S := Real.sqrt q
  have qp : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1≤S := Real.one_le_sqrt.mpr (by dsimp [q,residueSize];exact_mod_cast Fintype.card_pos (α:=k))
  let mask (y : k) := y≠0 ∧ (y+u≠0 ∧ y+d≠0)
  let f (t : Vec k 3) := if mask (t 0) ∧ eval t Q=0 then
    (quadraticChar k (t 0):ℂ)*ψ (eval (Fin.snoc t ((t 0)⁻¹)) P) else 0
  let row (s : k) := ∑ y : k,∑ w : k,f ![y,s*y,w]
  have line (s a b c : k) (g : k → k) (form : ∀ y : k,g y=a*y+b*y⁻¹+c)
      (live : ∀ y : k,y≠0 → eval ![y,s*y,g y] Q=0) : ‖∑ y : k,f ![y,s*y,g y]‖≤K*S := by
    have eq (y : k) : f ![y,s*y,g y]=(if y≠0 ∧ (y+u≠0 ∧ y+d≠0) then
        (quadraticChar k y:ℂ)*ψ (eval ![y,s*y,a*y+b*y⁻¹+c,y⁻¹] P) else 0) := by
      change f ![y,s*y,g y]=(if mask y then _ else 0)
      by_cases on : mask y
      · have snoc : Fin.snoc ![y,s*y,g y] (y⁻¹)=![y,s*y,a*y+b*y⁻¹+c,y⁻¹] := by
          rw [form];funext i;fin_cases i <;> rfl
        simp only [f,Matrix.cons_val_zero,on,live y on.1,and_self,ite_true,snoc]
      · simp only [f,Matrix.cons_val_zero,on,false_and,ite_false]
    simp_rw [eq]
    exact (curve k ((le_max_left ..).trans_lt high) ψ nt P deg s a b c u d).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _))
  have dead (s y w : k) (no : κ s*y^2+δ s*y*w≠μ) : f ![y,s*y,w]=0 :=
    ite_eq_right (fun hit ↦ no ((compat _ _ _).mp hit.2))
  have normal (s : k) (good : δ s≠0) : ‖row s‖≤K*S := by
    let g (y : k) := -(κ s/δ s)*y+(μ/δ s)*y⁻¹
    have test (y w : k) (ny : y≠0) : κ s*y^2+δ s*y*w=μ ↔ w=g y := by
      change _ ↔ w= -(κ s/δ s)*y+(μ/δ s)*y⁻¹
      field_simp [good,ny]
      constructor <;> intro h <;> linear_combination h
    have middle (y : k) : (∑ w : k,f ![y,s*y,w])=f ![y,s*y,g y] := by
      by_cases ny : y=0
      · subst y;simp [f,mask]
      · exact sum_eq_single_of_mem (g y) (mem_univ _) (fun w _ ne ↦ dead s y w (fun hit ↦ ne ((test y w ny).mp hit)))
    change ‖∑ y : k,∑ w : k,f ![y,s*y,w]‖≤_
    simp_rw [middle]
    exact line s _ _ 0 g (fun _ ↦ (add_zero _).symm) (fun y ny ↦ (compat y s (g y)).mpr ((test y (g y) ny).mpr rfl))
  have exceptional (s : k) (bad : δ s=0) : ‖row s‖≤q*(K*S) := by
    by_cases all : κ s=0 ∧ μ=0
    · have each (w : k) : ‖∑ y : k,f ![y,s*y,w]‖≤K*S := by
        exact line s 0 0 w (fun _ ↦ w) (fun _ ↦ by ring) (fun y _ ↦ (compat _ _ _).mpr (by rw [bad,all.1,all.2];ring))
      change ‖∑ y : k,∑ w : k,f ![y,s*y,w]‖≤_
      rw [sum_comm]
      exact (norm_sum_le ..).trans ((sum_le_sum (fun w _ ↦ each w)).trans_eq (by simp [q,residueSize]))
    let Y := univ.filter (fun y : k ↦ κ s*y^2=μ)
    have cap : Y.card≤2 := by
      by_cases nz : κ s=0
      · have nμ : μ≠0 := fun h ↦ all ⟨nz,h⟩
        simp [Y,nz,Ne.symm nμ]
      let Z := univ.filter (fun y : k ↦ y^2=μ/κ s)
      have eq : Y=Z := by
        ext y;simp only [Y,Z,mem_filter,mem_univ,true_and,eq_div_iff nz,mul_comm (κ s)]
      have sq : (Z.card:ℤ)=quadraticChar k (μ/κ s)+1 := by
        simpa only [Z,Set.toFinset_ofPred] using quadraticChar_card_sqrts (by omega : ringChar k≠2) (μ/κ s)
      rw [eq]
      rcases quadraticChar_isQuadratic k (μ/κ s) with h|h|h <;> omega
    have point (y w : k) : ‖f ![y,s*y,w]‖≤1 := by
      by_cases good : mask y ∧ eval ![y,s*y,w] Q=0
      · simp only [f,Matrix.cons_val_zero,good]
        rcases quadraticChar_isQuadratic k y with h|h|h <;> rw [h] <;> norm_num
      · simp only [f,Matrix.cons_val_zero,good,ite_false,norm_zero,zero_le_one]
    have vanish (y : k) (miss : y∉Y) : (∑ w : k,f ![y,s*y,w])=0 := sum_eq_zero fun w _ ↦
      dead s y w (fun h ↦ miss (mem_filter.mpr ⟨mem_univ _,by simpa [bad] using h⟩))
    change ‖∑ y : k,∑ w : k,f ![y,s*y,w]‖≤_
    rw [←sum_subset (subset_univ Y) (fun y _ h ↦ vanish y h)]
    calc
      _ ≤ ∑ _ ∈ Y,q := (norm_sum_le ..).trans (sum_le_sum fun y _ ↦ (norm_sum_le ..).trans
          ((sum_le_sum fun w _ ↦ point y w).trans_eq (by simp [q,residueSize])))
      _ ≤ 2*q := by rw [sum_const,nsmul_eq_mul];apply mul_le_mul_of_nonneg_right _ qp.le;exact_mod_cast cap
      _ ≤ q*(K*S) := by
        rw [mul_comm 2 q]
        exact mul_le_mul_of_nonneg_left ((le_max_right ..).trans (le_mul_of_one_le_right kp.le one)) qp.le
  let E : (k × k × k) ≃ Vec k 3 := {
    toFun := fun z ↦ ![z.1,z.2.1,z.2.2]
    invFun := fun t ↦ (t 0,t 1,t 2)
    left_inv := by rintro ⟨y,z,w⟩;rfl
    right_inv := by intro t;funext i;fin_cases i <;> rfl }
  have swap (y : k) : (∑ z : k,∑ w : k,f ![y,z,w])=∑ s : k,∑ w : k,f ![y,s*y,w] := by
    by_cases zero : y=0
    · subst y;simp [f,mask]
    exact (Equiv.sum_comp (Equiv.mulRight₀ y zero) (fun z ↦ ∑ w : k,f ![y,z,w])).symm
  have total : (∑ t : Vec k 3,f t)=∑ s : k,row s := by
    rw [←E.sum_comp,Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    change (∑ y : k,∑ z : k,∑ w : k,f ![y,z,w])=_
    simp_rw [swap]
    exact sum_comm
  have initial : quadricSignedLevelSum Q P u d ψ=∑ t : Vec k 3,f t := by
    apply sum_congr rfl
    intro t _
    dsimp only [f,mask]
    split_ifs <;> tauto
  rw [initial,total]
  have lim (s : k) : ‖row s‖≤K*S+(if δ s=0 then q*(K*S) else 0) := by
    by_cases bad : δ s=0
    · rw [ite_eq_left bad];exact (exceptional s bad).trans (le_add_of_nonneg_left (mul_nonneg kp.le (Real.sqrt_nonneg _)))
    · simpa only [ite_eq_right bad,add_zero] using normal s bad
  have bound : ((univ.filter (fun s ↦ δ s=0)).card:ℝ)≤1 := by exact_mod_cast count
  calc
    _ ≤ ∑ s : k,(K*S+(if δ s=0 then q*(K*S) else 0)) := (norm_sum_le ..).trans (sum_le_sum fun s _ ↦ lim s)
    _ ≤ q*(K*S)+q*(K*S) := by
      simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←sum_filter]
      apply add_le_add (show (Fintype.card k:ℝ)*(K*S)≤q*(K*S) from le_rfl)
      exact (mul_le_mul_of_nonneg_right bound (mul_nonneg qp.le (mul_nonneg kp.le (Real.sqrt_nonneg _)))).trans_eq (one_mul _)
    _ = _ := by rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add qp,Real.rpow_one,←Real.sqrt_eq_rpow];ring

end DimensionGrowth
