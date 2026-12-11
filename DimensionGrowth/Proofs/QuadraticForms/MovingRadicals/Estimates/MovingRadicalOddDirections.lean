/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalPrincipalPhase
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalPlaneCounts
import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilOddScaleWeil
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayUniformBounds
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Odd tangent rank forces square-root cancellation on each punctured
normal scale, including when all additive Laurent coefficients vanish.
The two original endpoint tests remove boundedly many scales from every
line that meets their intersection. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay
variable {k : Type} [Field k] [Fintype k] {N r d : ℕ}

theorem scaleEndpoints_card (D : Poly k 2) (hom : D.IsHomogeneous d)
    (q u v : Vec k 2) (present : ∃ c : k,eval (c • q+u) D≠0 ∧ eval (c • q+v) D≠0) :
    (univ.filter fun c : k ↦ ¬(eval (c • q+u) D≠0 ∧ eval (c • q+v) D≠0)).card≤2*d := by
  let J (w : Vec k 2) (i : Fin 2) : Poly k 1 := X 0*C (q i)+C (w i)
  let G := aeval (J u) D*aeval (J v) D
  have val (w : Vec k 2) (c : k) : eval (fun _ : Fin 1 ↦ c) (aeval (J w) D)=eval (c • q+w) D := by
    change aeval (R:=k) (fun _ : Fin 1 ↦ c) (aeval (J w) D)=_
    rw [comp_aeval_apply,aeval_eq_eval]
    apply congrArg (fun z ↦ eval z D)
    funext i;simp [J]
  have nz : G≠0 := by
    obtain ⟨c,ha,hb⟩ := present
    intro z
    have eq := congrArg (eval (fun _ : Fin 1 ↦ c)) z
    exact mul_ne_zero ha hb (by simpa only [G,map_mul,val,map_zero] using eq)
  have degree (w : Vec k 2) : (aeval (J w) D).totalDegree≤d := (totalDegree_aeval_le (D:=1) D (fun i _ ↦
    (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (by simp)) (by simp)))).trans (by simpa using hom.totalDegree_le)
  have cost := finiteFieldPolynomial_zeroCard (n:=0) G nz
  let S := univ.filter fun z : Vec k 1 ↦ eval z G=0
  have cx : S.card≤2*d := by
    rw [show {z | eval z G=0}=(S : Set (Vec k 1)) by ext z;simp [S],Set.ncard_coe_finset,pow_zero,mul_one] at cost
    exact cost.trans ((totalDegree_mul ..).trans ((Nat.add_le_add (degree u) (degree v)).trans (by omega)))
  apply (card_le_card_of_injOn (f:=fun c : k ↦ (fun _ : Fin 1 ↦ c)) (t:=S) ?_ ?_).trans cx
  · intro c hc
    have absent := (mem_filter.mp hc).2
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [show G=_ from rfl,map_mul,val,val]
    exact not_ne_iff.mp (fun nz ↦ absent (mul_ne_zero_iff.mp nz))
  · intro c _ c' _ eq;exact congrFun eq 0

theorem oddDirectionWeil (N : ℕ) : ∃ (C : ℝ) (p : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],
    p<ringChar k → ∀ (P : Pencil k N) (F : Poly k (N+2)),
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (q : Vec k 2),Odd (P.matrix q).rank → eta P q=0 → ∀ (σ : k),σ≠0 → ∀ (v : Vec k N) (l : Vec k 2)
      (ψ : AddChar k ℂ),ψ≠1 → ‖∑ t : k,if t=0 then 0 else rayTangentSum ψ F q σ t v l‖≤
        C*residueSize k^((N:ℝ)-(P.matrix q).rank/2+1/2) := by
  obtain ⟨C,p,pc,scale⟩ := RegularPencil.oddScaleWeil
  refine ⟨C,max p 2,pc,?_⟩
  intro k _ _ large P F model q parity van σ ns v l ψ nt
  have odd : ringChar k≠2 := by omega
  let A := P.matrix q
  let G := rayGauss ψ P q
  let χ := (quadraticChar k).ringHomComp (Int.castRingHom ℂ)
  have sym : A.IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  obtain ⟨b,bq⟩ := (radicalRestriction_zero_iff A sym _).mp van
  by_cases can : radicalRestriction A v=0
  swap
  · have dead (t : k) : rayTangentSum ψ F q σ t v l=0 := by
      by_contra live
      have h := rayTangent_compatible ψ nt odd P model q σ t v l live
      change _ • eta P q+radicalRestriction A v=0 at h
      simp only [van,smul_zero,zero_add] at h;exact can h
    simp only [dead,ite_self,sum_const_zero,norm_zero];exact mul_nonneg pc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨y,vy⟩ := (radicalRestriction_zero_iff A sym _).mp can
  let c := σ*(eval q P.C-quad A b/4)
  let a := dot l q-dot b v/2
  let d := -quad A y/(4*σ)
  have chi (x : k) : χ x^A.rank=χ x := by
    change (quadraticChar k x:ℂ)^A.rank=(quadraticChar k x:ℂ)
    rcases quadraticChar_isQuadratic k x with h|h|h
    · rw [h,Int.cast_zero,zero_pow parity.pos.ne']
    · simp [h]
    · simp only [h,Int.cast_neg,Int.cast_one];exact (show Odd A.rank from parity).neg_one_pow
  have value (t : k) : (if t=0 then 0 else rayTangentSum ψ F q σ t v l)=(χ σ*G)*(χ t*ψ (c*t^3+a*t+d/t)) := by
    by_cases z : t=0
    · simp [z,χ]
    rw [ite_eq_right z,rayTangent_freeScale ψ nt odd P model q (mul_ne_zero ns z) v l b y bq vy]
    change ψ _*(χ (σ*t)^A.rank*G)=_
    rw [chi,map_mul]
    have eq : σ*t^3*(eval q P.C-quad A b/4)+t*(dot l q-dot b v/2)-quad A y/(4*(σ*t))=c*t^3+a*t+d/t := by
      dsimp only [c,a,d];ring_nf
    rw [eq];ring
  have unit : ‖χ σ‖=1 := by
    rcases quadraticChar_isQuadratic k σ with h|h|h
    all_goals change ‖(quadraticChar k σ:ℂ)‖=1
    all_goals first | exact (ns (quadraticChar_eq_zero_iff.mp h)).elim | rw [h];norm_num
  have normG : ‖G‖=residueSize k^((N:ℝ)-A.rank/2) := by
    have eq := (quadratic_rank_radical ψ nt odd A sym 0).1 (fun _ _ ↦ by simp [dot])
    simpa [G,rayGauss,A,phaseSum,dot] using eq
  simp_rw [value]
  rw [←mul_sum,norm_mul,norm_mul,unit,one_mul,normG]
  have est := scale k (by omega) ψ nt c a d
  apply (mul_le_mul_of_nonneg_left est (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq
  rw [Real.sqrt_eq_rpow,Real.rpow_add (show 0<residueSize k from Nat.cast_pos.mpr Fintype.card_pos)]
  unfold residueSize;ring

end DimensionGrowth.MovingRadical
