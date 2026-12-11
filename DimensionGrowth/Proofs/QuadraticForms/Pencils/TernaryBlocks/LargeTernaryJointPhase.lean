/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryRegularComplexity
import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantUniformGraph

/-! A single regular-centre phase for the whole scalar family of the count for a large ternary
quadratic block. The tangent frequency, the scalar sum, both endpoint translations and the three
normal frequencies may all vary at once. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth.RegularTernaryCentre
variable {k : Type} [Field k] {m : ℕ}
local notation "K" => Alg k

/-- Parameter order is tangent frequency, (σ,a,d), normal frequency.
The zero-scalar fibre is empty. -/
@[expose] def jointPhase (A : Mat K m) (B : Fin m → Poly K 3) (c : Poly K 3) :
    Phase k ((m+3)+3) 3 where
  domain z := {t | let s := back (m:=m) (n:=3) (front (n:=3) z)
                   s 0≠0 ∧ t 0*(t 0-s 1)*(t 0-s 2)≠0}
  value z := let u := front (n:=3) z
             let s := back (m:=m) (n:=3) u
             (phase A B c (front (n:=3) u) (s 0) (s 1) (s 2)).value (back (m:=m+3) z)
  unit _ t := t 0^m

theorem jointPhase_bounded (A : Mat K m) (B : Fin m → Poly K 3) (c : Poly K 3)
    (bh : ∀ i,(B i).totalDegree≤2) (ch : c.totalDegree≤3) :
    (jointPhase A B c).bounded (m+10) := by
  let Z := jointPhase A B c
  let p := (m+3)+3
  let n := p+3
  let v (i : Fin m) : Poly K n := X (((i.castAdd 3).castAdd 3).castAdd 3)
  let s (i : Fin 3) : Poly K n := X (((i.natAdd m).castAdd 3).castAdd 3)
  let l (i : Fin 3) : Poly K n := X ((i.natAdd (m+3)).castAdd 3)
  let t (i : Fin 3) : Poly K n := X (i.natAdd p)
  let J := rename (Fin.natAdd p : Fin 3 → Fin n) (R:=K)
  let Q := s 0*t 0
  let D := s 0*(t 0*(t 0-s 1)*(t 0-s 2))
  let h (i : Fin m) := s 0*J (B i)+v i
  let N := (s 0*J c+∑ i,l i*t i)*Q-∑ i,h i*∑ j,C (A i j)*h j
  have dt (i) : (t i).totalDegree=1 := totalDegree_X _
  have ds (i) : (s i).totalDegree=1 := totalDegree_X _
  have shift (i) : (t 0-s i).totalDegree≤1 := (totalDegree_sub ..).trans (by simp [ds,dt])
  have dd : D.totalDegree≤4 := (totalDegree_mul ..).trans ((Nat.add_le_add (ds _).le
    ((totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_mul ..).trans
      (Nat.add_le_add (dt _).le (shift _))) (shift _)))))
  have dq : Q.totalDegree≤2 := (totalDegree_mul ..).trans (by simp [ds,dt])
  have dh (i) : (h i).totalDegree≤3 := (totalDegree_add ..).trans (max_le
    ((totalDegree_mul ..).trans (Nat.add_le_add (ds _).le ((totalDegree_rename_le ..).trans (bh i))))
    (by simp [v]))
  have dn : N.totalDegree≤6 := by
    apply (totalDegree_sub ..).trans (max_le _ _)
    · apply (totalDegree_mul ..).trans (Nat.add_le_add _ dq)
      apply (totalDegree_add ..).trans (max_le _ _)
      · exact (totalDegree_mul ..).trans (Nat.add_le_add (ds _).le ((totalDegree_rename_le ..).trans ch))
      · exact totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans (by simp [l,dt])
    · apply totalDegree_finsetSum_le
      intro i _
      apply (totalDegree_mul ..).trans (Nat.add_le_add (dh i) (show _ ≤ 3 from ?_))
      apply totalDegree_finsetSum_le
      intro j _
      exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C,zero_add] using dh j)
  let W := {x : Vec K n | eval x D≠0}
  have dom : joint Z.domain=W := by ext x; simp [Z,jointPhase,joint,W,D,s,t,front,back,p]; rfl
  have den (x : Vec K n) (hx : eval x D≠0) : eval x Q≠0 := by
    simp only [D,map_mul,mul_ne_zero_iff] at hx
    exact (map_mul (eval x) _ _) ▸ mul_ne_zero hx.1 hx.2.1.1
  have pull (x : Vec K n) (f : Poly K 3) : eval x (J f)=eval (back x) f := eval_rename ..
  have rep (x : Vec K n) (hx : eval x D≠0) :
      Z.value (front (n:=3) x) (back (m:=p) x)*eval x Q=eval x N := by
    have nz := den x hx
    simp only [Q,s,t,eval_mul,eval_X] at nz
    simp only [Z,jointPhase,phase,N,Q,h,s,v,l,t,eval_sub,eval_add,eval_mul,eval_sum,eval_C,eval_X,pull,
      quad,Matrix.mulVec,dotProduct,dot,front,back,sub_mul,div_mul_cancel₀ _ nz]
  let U : Chart K n := ⟨[],[D]⟩
  have carrier : W=U.carrier := by ext; simp [W,U,Chart.carrier]
  have domain : complexity W (m+10) := by
    rw [carrier]
    exact ⟨by dsimp [n,p]; omega,[U],by simp,by simp [U,Chart.bounded]; omega,by simp⟩
  have un (x : Vec K n) : Z.unit (front (n:=3) x) (back (m:=p) x)=eval x ((t 0)^m) := by simp [Z,jointPhase,t,back]
  have ar : n+1 ≤ m+10 := by dsimp [n,p]; omega
  have du : ((t 0)^m).totalDegree ≤ m+10 := (totalDegree_pow ..).trans (by simp [dt])
  refine ⟨dom ▸ domain,?_,?_,?_,?_,?_⟩
  · rw [dom]
    exact RatioLeray.principalFractionGraph_complexity ar (by omega) D Q N _ (by omega) (by omega) (by omega) den rep
  · rw [dom]
    apply RatioLeray.principalFractionGraph_complexity ar (by omega) D 1 ((t 0)^m) _ (by omega) (by simp) du (by simp)
    intro x _
    simp [jointPhase,t,p]
  · rw [dom]
    exact fun x hx ↦ ⟨N,Q,den x hx,fun y hy _ ↦ rep y hy⟩
  · exact fun x _ ↦ ⟨(t 0)^m,1,by simp,fun y _ _ ↦ by simp [jointPhase,t,p]⟩
  · intro x hx
    have member := dom ▸ hx
    change eval x D≠0 at member
    change Z.unit (front (n:=3) x) (back (m:=p) x)≠0
    rw [un,map_pow]
    exact pow_ne_zero _ ((mul_ne_zero_iff.mp (show eval x (s 0)*eval x (t 0)≠0 by simpa only [Q,map_mul] using den x member)).2)

end DimensionGrowth.RegularTernaryCentre
