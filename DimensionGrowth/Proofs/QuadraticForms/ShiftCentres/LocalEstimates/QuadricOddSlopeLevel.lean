/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOddTorusCentreSum

/-! On a quadratic level with an isotropic second-normal direction,
fix z/y. The level on this plane is either a Laurent-linear curve, a
union of at most two constant-y lines, or the full plane itself. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem quadricOddTorus_slopeLevelSum (N : ℕ) :
    ∃ (A : ℝ) (p₀ : ℕ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k (N+3)) (M : Mat k N),M.IsSymm → Odd M.rank →
      ∀ (B : Fin N → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → ∀ (c : Poly k 3),c.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun u ↦ eval u c) x t) →
      ∀ (σ : k),σ≠0 → ∀ (v : Vec k N) (l : Vec k 3) (u d μ : k) (κ δ : k → k), (univ.filter fun s ↦ δ s=0).card≤1 →
      (∀ y s w : k,v+σ • quadricZeroCentreOutputs B ![y,s*y,w]∈M.mulVecLin.range ↔ κ s*y^2+δ s*y*w=μ) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 →
      ‖∑ t : Vec k 3,if t 0≠0 ∧ (t 0+u≠0 ∧ t 0+d≠0) then quadricCentredRay F ψ σ v l t else 0‖≤
        A*residueSize k^((N:ℝ)-M.rank/2+3/2) := by
  obtain ⟨A,p,ap,curve⟩ := quadricOddTorus_centreSum N
  let K := max A 2
  have kp : 0<K := ap.trans_le (le_max_left ..)
  refine ⟨2*K,max p 2,by positivity,?_⟩
  intro k _ _ high F M sym parity B bh c ch model σ ns v l u d μ κ δ count compat ψ nt
  let q := residueSize k
  let α := (N:ℝ)-M.rank/2
  let Q := q^(α+1/2)
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1≤q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have nQ : 0≤Q := Real.rpow_nonneg qp.le _
  let mask (y : k) := y≠0 ∧ (y+u≠0 ∧ y+d≠0)
  let f (t : Vec k 3) := if mask (t 0) then quadricCentredRay F ψ σ v l t else 0
  let row (s : k) := ∑ y : k,∑ w : k,f ![y,s*y,w]
  have line (s a b : k) (g : k → k) (form : ∀ y : k,g y=a*y+b*y⁻¹)
      (live : ∀ y : k,y≠0 → v+σ • quadricZeroCentreOutputs B ![y,s*y,g y]∈M.mulVecLin.range) :
      ‖∑ y : k,f ![y,s*y,g y]‖≤K*Q := by
    let T : Fin 3 → Poly k 2 := ![X 0,C s*X 0,C a*X 0+C b*X 1]
    have deg (i : Fin 3) : (T i).totalDegree≤1 := by
      fin_cases i
      · simp [T]
      · exact (totalDegree_mul ..).trans (by simp)
      · exact (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (by simp)) ((totalDegree_mul ..).trans (by simp)))
    have val (y : k) : (fun i ↦ eval ![y,y⁻¹] (T i))=![y,s*y,g y] := by
      funext i;fin_cases i <;> simp [T,form]
    have est := curve k ((le_max_left ..).trans_lt high) F M sym parity B bh c ch model σ ns v l u d T deg rfl
      (fun y ny ↦ by dsimp only;rw [val];exact live y ny) ψ nt
    dsimp only at est
    simp_rw [val] at est
    exact est.trans (mul_le_mul_of_nonneg_right (le_max_left ..) nQ)
  have dead (s y w : k) (no : κ s*y^2+δ s*y*w≠μ) : f ![y,s*y,w]=0 := by
    by_cases on : mask y
    · change (if mask y then _ else 0)=0
      rw [ite_eq_left on]
      exact quadricCentredRay_vanish_of_incompatible F M sym B _ model ψ nt (by omega) σ ns v l _ on.1
        (fun yes ↦ no ((compat _ _ _).mp yes))
    · exact ite_eq_right on
  have normal (s : k) (good : δ s≠0) : ‖row s‖≤K*Q := by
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
    exact line s _ _ g (fun _ ↦ rfl) (fun y ny ↦ (compat y s (g y)).mpr ((test y (g y) ny).mpr rfl))
  have exceptional (s : k) (bad : δ s=0) : ‖row s‖≤q*(K*Q) := by
    by_cases all : κ s=0 ∧ μ=0
    · have each (w : k) : ‖∑ y : k,f ![y,s*y,w]‖≤K*Q := by
        let T : Fin 3 → Poly k 2 := ![X 0,C s*X 0,C w]
        have deg (i : Fin 3) : (T i).totalDegree≤1 := by
          fin_cases i
          · simp [T]
          · exact (totalDegree_mul ..).trans (by simp)
          · simp [T]
        have val (y : k) : (fun i ↦ eval ![y,y⁻¹] (T i))=![y,s*y,w] := by funext i;fin_cases i <;> simp [T]
        have est := curve k ((le_max_left ..).trans_lt high) F M sym parity B bh c ch model σ ns v l u d T deg rfl
          (fun y _ ↦ by dsimp only;rw [val,compat,bad,all.1,all.2];ring) ψ nt
        dsimp only at est
        simp_rw [val] at est
        exact est.trans (mul_le_mul_of_nonneg_right (le_max_left ..) nQ)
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
    have point (y w : k) : ‖f ![y,s*y,w]‖≤q^α := by
      by_cases on : mask y
      swap
      · change ‖if mask y then _ else 0‖≤_
        rw [ite_eq_right on,norm_zero];exact Real.rpow_nonneg qp.le _
      let t : Vec k 3 := ![y,s*y,w]
      have ri : quadricCentreCoefficient t 0 σ 0≠0 := by simpa [quadricCentreCoefficient,t] using mul_ne_zero ns on.1
      obtain ⟨off,hit⟩ := quadricRegularCentre_tangentSum ψ nt (by omega) M sym B (fun z ↦ eval z c) 0 v t 0 l σ 0 ri
      change ‖if mask y then quadricCentredRay F ψ σ v l t else 0‖≤_
      rw [ite_eq_left on]
      by_cases keep : quadricCentreFrequency M B 0 v t 0 σ 0∈M.mulVecLin.range
      · simpa only [quadricCentredRay,quadricCentrePhase,model,zero_mul,add_zero] using (hit keep).le
      · rw [show quadricCentredRay F ψ σ v l t=0 from by simpa only [quadricCentredRay,quadricCentrePhase,model,zero_mul,add_zero] using off keep,norm_zero]
        exact Real.rpow_nonneg qp.le _
    have vanish (y : k) (miss : y∉Y) : (∑ w : k,f ![y,s*y,w])=0 := sum_eq_zero fun w _ ↦
      dead s y w (fun h ↦ miss (mem_filter.mpr ⟨mem_univ _,by simpa [bad] using h⟩))
    change ‖∑ y : k,∑ w : k,f ![y,s*y,w]‖≤_
    rw [←sum_subset (subset_univ Y) (fun y _ h ↦ vanish y h)]
    calc
      _ ≤ ∑ _ ∈ Y,q*q^α := (norm_sum_le ..).trans (sum_le_sum fun y _ ↦ (norm_sum_le ..).trans
          ((sum_le_sum fun w _ ↦ point y w).trans_eq (by simp [q,residueSize])))
      _ ≤ 2*(q*q^α) := by rw [sum_const,nsmul_eq_mul];apply mul_le_mul_of_nonneg_right _ (mul_nonneg qp.le (Real.rpow_nonneg qp.le _));exact_mod_cast cap
      _ ≤ q*(K*Q) := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (le_max_right ..) (Real.rpow_le_rpow_of_exponent_le one (by linarith : α≤α+1/2))
          (Real.rpow_nonneg qp.le _) kp.le) qp.le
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
  change ‖∑ t : Vec k 3,f t‖≤_
  rw [total]
  have lim (s : k) : ‖row s‖≤K*Q+(if δ s=0 then q*(K*Q) else 0) := by
    by_cases bad : δ s=0
    · rw [ite_eq_left bad];exact (exceptional s bad).trans (le_add_of_nonneg_left (mul_nonneg kp.le nQ))
    · simpa only [ite_eq_right bad,add_zero] using normal s bad
  have bound : ((univ.filter (fun s ↦ δ s=0)).card:ℝ)≤1 := by exact_mod_cast count
  have scale : q^(α+1/2+1)=Q*q := by rw [Real.rpow_add qp,Real.rpow_one]
  calc
    _ ≤ ∑ s : k,(K*Q+(if δ s=0 then q*(K*Q) else 0)) := (norm_sum_le ..).trans (sum_le_sum fun s _ ↦ lim s)
    _ ≤ q*(K*Q)+q*(K*Q) := by
      simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←sum_filter]
      apply add_le_add (show (Fintype.card k:ℝ)*(K*Q)≤q*(K*Q) from le_rfl)
      exact (mul_le_mul_of_nonneg_right bound (mul_nonneg qp.le (mul_nonneg kp.le nQ))).trans_eq (one_mul _)
    _ = _ := by rw [show (N:ℝ)-M.rank/2+3/2=α+1/2+1 by dsimp only [α];ring,scale];ring

end DimensionGrowth
