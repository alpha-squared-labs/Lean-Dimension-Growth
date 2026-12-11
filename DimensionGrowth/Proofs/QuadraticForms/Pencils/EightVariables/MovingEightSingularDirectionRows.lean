/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSingularDirectionSupport
import Mathlib.Tactic

/-! Nonzero compatibility vector on a singular pencil direction. The binary
quadratic sum is retained with its actual linear twist. Additional scalar
phases and either endpoint deletion may be inserted freely. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.MovingEightSingularDirection
variable {k : Type} [Field k] [Fintype k]

def scales (A D K : Vec k 3) (u r : k) : Finset k := univ.filter fun x ↦
  u ≠ 0 ∧ r ≠ 0 ∧ r ≠ 1 ∧ x ≠ 0 ∧ A+u • D+(u/(r*(1-r))*x^2) • K=0

/-- With `K_q` nonzero the compatibility equation has at most two original
scales for every fixed nonzero scalar and ratio. -/
theorem scales_card (A D K : Vec k 3) (nonzero : K ≠ 0) (u r : k) : (scales A D K u r).card ≤ 2 := by
  classical
  obtain ⟨i,ni⟩ : ∃ i, K i ≠ 0 := by by_contra! h; exact nonzero (funext h)
  let σ := u/(r*(1-r))
  let Q : Polynomial k := Polynomial.X^2 - Polynomial.C (-(A i+u*D i)/(σ*K i))
  have deg : Q.natDegree=2 := by dsimp [Q]; compute_degree; exact one_ne_zero
  have nz : Q ≠ 0 := fun e ↦ (by simp [e] at deg)
  refine (card_le_card (t:=Q.roots.toFinset) ?_).trans ((Multiset.toFinset_card_le _).trans (Q.card_roots'.trans deg.le))
  intro x hx
  obtain ⟨nu,nr,one,_,eq⟩ := (mem_filter.mp hx).2
  have ns : σ ≠ 0 := div_ne_zero nu (mul_ne_zero nr (sub_ne_zero.mpr one.symm))
  have row : A i+u*D i+(σ*x^2)*K i=0 := congrFun eq i
  apply Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr ?_)
  change Q.eval x=0
  simp only [Q,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,sub_eq_zero]
  apply (eq_div_iff (mul_ne_zero ns ni)).mpr
  linear_combination row

def binaryPhase (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (h l : Vec k 8) (u r x : k) (z : Vec k 2) : k :=
  let σ := u/(r*(1-r))
  let W i := eval h (MovingEightZeroCentre.weights P b H i)
  let linear : Vec k 2 := fun i ↦ (l ((![6,7] : Fin 2 → Fin 8) i)+u*W ((![6,7] : Fin 2 → Fin 8) i))+
    σ*x^2 * eval ![1,0] (P.b i)
  quad ((σ*x) • P.M₀) z + dot linear z

def binaryTerm (ψ : AddChar k ℂ) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (h l : Vec k 8) (u r x : k) : ℂ :=
  phaseSum ψ Set.univ (binaryPhase P b H h l u r x)

private theorem binaryTerm_le (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (h l : Vec k 8) (u r x : k)
    (nu : u ≠ 0) (nr : r ≠ 0) (one : r ≠ 1) (nx : x ≠ 0) :
    ‖binaryTerm ψ P b H h l u r x‖ ≤ residueSize k^(2-(P.M₀.rank:ℝ)/2) := by
  let scale := u/(r*(1-r))*x
  have ns : scale ≠ 0 := mul_ne_zero (div_ne_zero nu (mul_ne_zero nr (sub_ne_zero.mpr one.symm))) nx
  let W i := eval h (MovingEightZeroCentre.weights P b H i)
  let t : Vec k 2 := fun i ↦ (l ((![6,7] : Fin 2 → Fin 8) i)+u*W ((![6,7] : Fin 2 → Fin 8) i))+
    u/(r*(1-r))*x^2*eval ![1,0] (P.b i)
  have g := quadratic_rank_radical ψ nt odd (scale • P.M₀) (P.sym₀.smul scale) t
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ns)] at g
  by_cases ok : ∀ v, (scale • P.M₀).mulVec v=0 → dot t v=0
  · exact (g.1 ok).le
  push Not at ok
  change ‖phaseSum ψ Set.univ (fun z ↦ quad (scale • P.M₀) z+dot t z)‖ ≤ _
  rw [g.2 ok,norm_zero]
  exact Real.rpow_nonneg (by unfold residueSize; positivity) _

/-- Contribution at a fixed original shift and frequency in the adapted
bases. The two free inputs are the remaining scalar phase and endpoint cut
after the longitudinal output equation has determined `X`. -/
def contribution (ψ : AddChar k ℂ) (rad : Bool) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (h l : Vec k 8) (phase : k → k → k → k) (keep : k → k → k → Prop) : ℂ :=
  (Fintype.card k:ℂ) * ∑ u : k, ∑ r : k,
    ∑ x ∈ scales (project rad l) (displacement rad P b H h) (ray rad P b H) u r,
      if keep u r x then ψ (phase u r x) * binaryTerm ψ P b H h l u r x else 0

/-- The free-scalar bound is `2q^(5-rank/2)`. Off the joint exceptional
locus the scalar is unique, improving the bound to `2q^(4-rank/2)`. -/
theorem contribution_rows (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (rad : Bool) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (nonzero : ray rad P b H ≠ 0)
    (h l : Vec k 8) (phase : k → k → k → k) (keep : k → k → k → Prop) :
    let S := contribution ψ rad P b H h l phase keep
    ‖S‖ ≤ 2*residueSize k^(5-(P.M₀.rank:ℝ)/2) ∧
      (Fin.append h l ∉ exceptional rad P b H → ‖S‖ ≤ 2*residueSize k^(4-(P.M₀.rank:ℝ)/2)) := by
  classical
  let A := project rad l
  let D := displacement rad P b H h
  let K := ray rad P b H
  let X (u r) := scales A D K u r
  let q := residueSize k
  let t := (2:ℝ)-(P.M₀.rank:ℝ)/2
  have qp : 0<q := by dsimp [q,residueSize]; positivity
  have qt : 0≤q^t := Real.rpow_nonneg qp.le _
  let one (u r) := ∑ x ∈ X u r, if keep u r x then ψ (phase u r x) * binaryTerm ψ P b H h l u r x else 0
  have per (u r) : ‖one u r‖ ≤ 2*q^t := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _x ∈ X u r, q^t := sum_le_sum fun x hx ↦ by
        obtain ⟨nu,nr,one,nx,_⟩ := (mem_filter.mp hx).2
        split_ifs
        · rw [norm_mul,AddChar.norm_apply,one_mul]
          exact binaryTerm_le ψ nt odd P b H h l u r x nu nr one nx
        · simpa using qt
      _ = ((X u r).card:ℝ)*q^t := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast scales_card A D K nonzero u r) qt
  let F (u) := ∑ r : k, one u r
  have fixed (u) : ‖F u‖ ≤ q*(2*q^t) := (norm_sum_le ..).trans ((sum_le_sum (fun r _ ↦ per u r)).trans_eq (by simp [q,residueSize]))
  let Y := univ.filter (fun u ↦ ∃ r, (X u r).Nonempty)
  have only : (∑ u : k, F u) = ∑ u ∈ Y, F u := by
    symm
    apply sum_subset (subset_univ Y)
    intro u _ out
    have empty (r) : X u r = ∅ := not_nonempty_iff_eq_empty.mp (fun h ↦ out (mem_filter.mpr ⟨mem_univ _,r,h⟩))
    simp [F,one,empty]
  have cap : ‖contribution ψ rad P b H h l phase keep‖ ≤ q*((Y.card:ℝ)*(q*(2*q^t))) := by
    change ‖(Fintype.card k:ℂ) * ∑ u, F u‖ ≤ _
    rw [norm_mul,Complex.norm_natCast,only]
    apply mul_le_mul_of_nonneg_left _ qp.le
    exact (norm_sum_le ..).trans ((sum_le_sum (fun u _ ↦ fixed u)).trans_eq (by simp))
  have power (n : ℕ) : q^n*q^t = q^((n:ℝ)+t) := by rw [←Real.rpow_natCast,←Real.rpow_add qp]
  intro S
  constructor
  · have card : (Y.card:ℝ) ≤ q := by dsimp [q,residueSize]; exact_mod_cast card_le_univ Y
    calc
      ‖S‖ ≤ q*(q*(q*(2*q^t))) := cap.trans (by gcongr)
      _ = 2*(q^3*q^t) := by ring
      _ = _ := by rw [power]; dsimp only [t]; congr 2; push_cast; ring
  · intro good
    have unique := Finset.card_le_one.mpr (show ∀ a∈Y, ∀ b∈Y, a=b from by
      intro u hu v hv
      obtain ⟨r,x,hx⟩ := (mem_filter.mp hu).2
      obtain ⟨s,y,hy⟩ := (mem_filter.mp hv).2
      by_contra different
      have forced := twoScalars different (mem_filter.mp hx).2.2.2.2.2 (mem_filter.mp hy).2.2.2.2.2
      apply good
      have fh : front (n:=8) (Fin.append h l) = h := funext (Fin.append_left h l)
      have fl : back (m:=8) (Fin.append h l) = l := funext (Fin.append_right h l)
      simpa only [exceptional,Set.mem_ofPred_eq,fh,fl] using forced)
    calc
      ‖S‖ ≤ q*(1*(q*(2*q^t))) := cap.trans (by gcongr; exact_mod_cast unique)
      _ = 2*(q^2*q^t) := by ring
      _ = _ := by rw [power]; dsimp only [t]; congr 2; push_cast; ring

end DimensionGrowth.MovingEightSingularDirection
