/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourRayCut
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourRayBound

/-! Activity at one point of the common-factor plane bounds the whole
normal sum. On the vanishing quadratic cut the trivial tangent Gauss
bound suffices, and the other directions have a nonconstant scale phase. -/
public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.NineRankFour

theorem linearRayCone :
    ∃ (A : ℝ) (p₀ : ℕ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
    ∀ (F : Poly k 9) (M : Mat k 6),M.IsSymm → M.rank=4 →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
    ∀ (C : Poly k 3),C.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s C) x t) →
    ∀ (J : Dual k (Vec k 3)), J≠0 → (∀ P∈(quadricRadicalOutputMap M B).range,functionalPolynomial J∣P) →
    ∀ (q : Vec k 3), J q=0 → ∀ (v y : Vec k 6),M*ᵥy=v → ∀ (l : Vec k 3), eval q (rayCut B y l)≠0 →
    ∀ (σ u w : k),σ≠0 → ∀ (ψ : AddChar k ℂ),ψ≠1 →
    ‖∑ t : Vec k 3,if t 0≠0 ∧ (t 0+u≠0 ∧ t 0+w≠0) then quadricCentredRay F ψ σ v l t else 0‖
      ≤ A*residueSize k^(11/2:ℝ) := by
  obtain ⟨A,p,pos,ray⟩ := normalizedRay_bound
  refine ⟨4*A+3,max p 2,by linarith,?_⟩
  intro k _ _ char F M sym rk B bh ess C ch model J nj div q jq v y vy l active σ u w ns ψ nt
  let Q := residueSize k
  let H := rayCut B y l
  have dh := rayCut_homogeneous B bh y l
  let g (t : Vec k 3) := if t 0≠0 ∧ (t 0+u≠0 ∧ t 0+w≠0) then quadricCentredRay F ψ σ v l t else 0
  let f (t : Vec k 3) := if eval t H≠0 then g t else 0
  let b (t : Vec k 3) := if eval t H=0 then g t else 0
  have qp : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have live (t : Vec k 3) (hit : g t≠0) : t 0≠0 ∧ quadricZeroCentreOutputs B t∈M.mulVecLin.range := by
    have mask : t 0≠0 ∧ (t 0+u≠0 ∧ t 0+w≠0) := by by_contra h;exact hit (ite_eq_right h)
    refine ⟨mask.1,?_⟩
    by_contra h
    have outside : v+σ • quadricZeroCentreOutputs B t∉M.mulVecLin.range := by
      intro on
      have sc := M.mulVecLin.range.sub_mem on (show v∈M.mulVecLin.range from ⟨y,vy⟩)
      rw [add_sub_cancel_left] at sc
      exact h ((Submodule.smul_mem_iff _ ns).mp sc)
    exact hit ((ite_eq_left mask).trans (quadricCentredRay_vanish_of_incompatible F M sym B _ model ψ nt
      (by omega) σ ns v l t mask.1 outside))
  have flive (t : Vec k 3) (hit : f t≠0) := live t (fun z ↦ hit (by simp [f,z]))
  have byRay (z : Vec k 3) (first : z 0=1) (can : quadricZeroCentreOutputs B z∈M.mulVecLin.range) :
      ‖∑ t : k,f (t • z)‖≤A*Q^(9/2:ℝ) := by
    have sc (t : k) : eval (t • z) H=t^2*eval z H := dh.eval_smul t z
    by_cases root : eval z H=0
    · simp [f,sc,root];exact mul_nonneg pos.le (Real.rpow_nonneg qp.le _)
    obtain ⟨m,hm⟩ := can
    change M*ᵥm=quadricZeroCentreOutputs B z at hm
    have eq : dot m v=dot y (quadricZeroCentreOutputs B z) := by
      change m ⬝ᵥ v=y ⬝ᵥ quadricZeroCentreOutputs B z
      rw [←vy,sym.dotProduct_mulVec_comm,hm]
    have four : (2:k)≠0 := Ring.two_ne_zero (by omega)
    have sig : dot l z-dot m v/2≠0 := by
      intro fail;apply root;rw [rayCut_eval,first,mul_one,←eq];field_simp [four] at fail;linear_combination fail
    have lim := ray k ((le_max_left ..).trans_lt char) F M sym rk B bh C ch model z first m v y hm vy l σ u w ns
      (Or.inr (Or.inl sig)) ψ nt
    apply le_trans _ lim;apply le_of_eq;congr 1;apply sum_congr rfl;intro t _
    by_cases nz : t=0
    · simp [f,g,nz]
    · simp only [f,sc,mul_ne_zero (pow_ne_zero 2 nz) root,ne_eq,not_false_eq_true,ite_true,g,
        Pi.smul_apply,smul_eq_mul,first,mul_one]
  have good := coneDirections M sym rk B bh ess f flive _ (mul_nonneg pos.le (Real.rpow_nonneg qp.le _)) byRay
  let Z := univ.filter fun t : Vec k 3 ↦ quadricZeroCentreOutputs B t∈M.mulVecLin.range ∧ eval t H=0
  have count : (Z.card:ℝ)≤3*Q := by
    have cap := badRayVectors_card M sym rk B bh ess J nj div H dh.totalDegree_le jq active
    have n : Z.card≤3*Fintype.card k := by simpa only [←Set.ncard_coe_finset,Z,coe_filter,mem_univ,true_and] using cap
    change _≤3*(Fintype.card k:ℝ);exact_mod_cast n
  have each (t : Vec k 3) : ‖b t‖≤(if t∈Z then Q^4 else 0) := by
    by_cases hit : b t=0
    · rw [hit,norm_zero];split_ifs <;> positivity
    have zero : eval t H=0 := by by_contra h;exact hit (ite_eq_right h)
    have alive : g t≠0 := fun z ↦ hit (by simp [b,z])
    have ⟨first,can⟩ := live t alive
    have mask : t 0≠0 ∧ (t 0+u≠0 ∧ t 0+w≠0) := by by_contra h;exact alive (ite_eq_right h)
    have den : quadricCentreCoefficient t 0 σ 0≠0 := by simpa [quadricCentreCoefficient] using mul_ne_zero ns first
    have lifted : v+σ • quadricZeroCentreOutputs B t∈M.mulVecLin.range := M.mulVecLin.range.add_mem ⟨y,vy⟩ (M.mulVecLin.range.smul_mem σ can)
    have gauss := (quadricRegularCentre_tangentSum ψ nt (by omega) M sym B (fun s ↦ eval s C) 0 v t 0 l σ 0 den).2
      (by simpa [quadricCentreFrequency] using lifted)
    rw [rk] at gauss
    rw [ite_eq_left (mem_filter.mpr ⟨mem_univ _,can,zero⟩),show b t=quadricCentredRay F ψ σ v l t from (ite_eq_left zero).trans (ite_eq_left mask)]
    norm_num only [Nat.cast_ofNat,show (6:ℝ)-4/2=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at gauss
    apply le_of_eq
    convert gauss using 1
    · simp only [quadricCentredRay,quadricCentrePhase,model,zero_mul,add_zero]
    · exact (Real.rpow_natCast Q 4).symm
  have bad := (norm_sum_le univ b).trans (sum_le_sum (s:=univ) (fun t _ ↦ each t))
  have cardinal : (∑ t : Vec k 3,if t∈Z then Q^4 else 0)=(Z.card:ℝ)*Q^4 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  rw [cardinal] at bad
  have sum : ∑ t,g t=(∑ t,f t)+∑ t,b t := by
    rw [←sum_add_distrib];apply sum_congr rfl;intro t _;by_cases root : eval t H=0 <;> simp [f,b,root]
  change ‖∑ t,g t‖≤_
  rw [sum]
  apply (norm_add_le ..).trans ((add_le_add good (bad.trans (mul_le_mul_of_nonneg_right count (pow_nonneg qp.le 4)))).trans _)
  change 4*Q*(A*Q^(9/2:ℝ))+3*Q*Q^4≤(4*A+3)*Q^(11/2:ℝ)
  have add : Q*Q^(9/2:ℝ)=Q^(11/2:ℝ) := by rw [show (11/2:ℝ)=1+9/2 by norm_num,Real.rpow_add qp,Real.rpow_one]
  have small : Q^5≤Q^(11/2:ℝ) := by rw [←Real.rpow_natCast Q 5];exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left small (show (0:ℝ)≤3 by norm_num),congrArg (fun x ↦ 4*A*x) add]

end DimensionGrowth.NineRankFour
