/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisCritical
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroConicGauss
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums

/-! On zero displacement in the exceptional binary direction, the matched
scalar pair and endpoint are parametrised by a punctured affine line over
each nonzero x. The remaining scalar has a quadratic Gauss phase. -/
@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.SixOutputPureAxis
open SixOutputMixedFrame
variable {k : Type} [Field k]

private def totalScalar (V x : k) := -V/x^2
private def endpoint (V U W x r : k) := (U*x+r*W*x^2)/V

private theorem stationary_allowed (W V U b r x w : k) : allowed 0 W V U b r x w ↔
    x≠0 ∧ V≠0 ∧ (r≠0 ∧ r≠totalScalar V x) ∧ b=totalScalar V x-r ∧ w=endpoint V U W x r := by
  constructor
  · rintro ⟨ns,hx,_,_,eq₀,eq₁⟩
    have hb := left_ne_zero_of_mul (left_ne_zero_of_mul ns)
    have hr := right_ne_zero_of_mul (left_ne_zero_of_mul ns)
    have hs := right_ne_zero_of_mul ns
    have ev : (b+r)*x^2= -V := by simpa [add_mul] using eq₀
    have nv : V≠0 := fun h ↦ (mul_ne_zero hs (pow_ne_zero 2 hx)) (ev.trans (by simp [h]))
    have sv : totalScalar V x=b+r := (div_eq_iff (pow_ne_zero 2 hx)).mpr ev.symm
    refine ⟨hx,nv,⟨hr,fun h ↦ hb (by rw [sv] at h; linear_combination -h)⟩,by rw [sv];ring,?_⟩
    apply (eq_div_iff nv).mpr
    simp only [add_zero] at eq₁
    linear_combination w*ev - x*eq₁
  · rintro ⟨hx,nv,⟨hr,hr'⟩,rfl,rfl⟩
    have sn : totalScalar V x≠0 := div_ne_zero (neg_ne_zero.mpr nv) (pow_ne_zero _ hx)
    have hb : totalScalar V x-r≠0 := sub_ne_zero.mpr hr'.symm
    have tm : (totalScalar V x-r)*x+r*(x+0)=totalScalar V x*x := by ring
    have eq₀ : totalScalar V x*x^2= -V := div_mul_cancel₀ _ (pow_ne_zero _ hx)
    refine ⟨?_,hx,by simpa,tm ▸ mul_ne_zero sn hx,?_,?_⟩
    · simpa only [sub_add_cancel] using mul_ne_zero (mul_ne_zero hb hr) sn
    · linear_combination eq₀
    · dsimp [totalScalar,endpoint]
      field_simp [hx,nv]
      ring

variable [Fintype k]

def scalarSum (ψ : AddChar k ℂ) (P W V U C D L E : k) :=
  ∑ b : k,∑ r : k,∑ x : k,∑ w : k,if allowed P W V U b r x w then
    ψ (phase P W C D L E r x w) else 0

private def cutPhase (ψ : AddChar k ℂ) (W V U C D L E x : k) :=
  ∑ r : k,if r≠0 ∧ r≠totalScalar V x then
    ψ (phase 0 W C D L E r x (endpoint V U W x r)) else 0

private theorem stationary_sum (ψ : AddChar k ℂ) (W V U C D L E : k) :
    scalarSum ψ 0 W V U C D L E =
      ∑ x : k,if x≠0 ∧ V≠0 then cutPhase ψ W V U C D L E x else 0 := by
  let I (b r x w : k) := if allowed 0 W V U b r x w then ψ (phase 0 W C D L E r x w) else 0
  change (∑ b : k,∑ r : k,∑ x : k,∑ w : k,I b r x w)=_
  calc
    _ = ∑ x : k,∑ r : k, ∑ b : k,∑ w : k,I b r x w := by
      rw [sum_comm]; exact (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm
    _ = _ := by
      apply sum_congr rfl;intro x _
      by_cases nx : x≠0 ∧ V≠0
      · rw [ite_eq_left nx]
        apply sum_congr rfl;intro r _
        by_cases nr : r≠0 ∧ r≠totalScalar V x
        · rw [ite_eq_left nr]
          have reduce (b : k) : (∑ w : k,I b r x w) =
              if b=totalScalar V x-r then ψ (phase 0 W C D L E r x (endpoint V U W x r)) else 0 := by
            by_cases h : b=totalScalar V x-r <;> simp [I,stationary_allowed,nx.1,nx.2,nr.1,nr.2,h]
          simp [reduce]
        · have remove (b w : k) : I b r x w=0 := by simp [I,stationary_allowed,nr]
          simp [remove,nr]
      · have remove (b r w : k) : I b r x w=0 := by
          rw [show I b r x w=if allowed 0 W V U b r x w then _ else 0 from rfl]
          exact ite_eq_right fun hit ↦ nx ⟨((stationary_allowed ..).mp hit).1,((stationary_allowed ..).mp hit).2.1⟩
        simp [remove,nx]

theorem masked_line_bound (ψ : AddChar k ℂ) (S : k → Prop) [DecidablePred S] (f : k → k) :
    ‖∑ r : k,if S r then ψ (f r) else 0‖≤residueSize k := by
  have small (r : k) : ‖if S r then ψ (f r) else 0‖≤1 := by split_ifs <;> simp
  exact ((norm_sum_le ..).trans (sum_le_sum fun i _ ↦ small i)).trans_eq (by simp [residueSize])

theorem stationary_trivial (ψ : AddChar k ℂ) (W V U C D L E : k) :
    ‖scalarSum ψ 0 W V U C D L E‖≤residueSize k^2 := by
  rw [stationary_sum]
  have small (x : k) : ‖if x≠0 ∧ V≠0 then cutPhase ψ W V U C D L E x else 0‖≤residueSize k := by
    split_ifs
    · simpa only [cutPhase] using masked_line_bound ψ (fun r ↦ r≠0 ∧ r≠totalScalar V x)
        (fun r ↦ phase 0 W C D L E r x (endpoint V U W x r))
    · rw [norm_zero];exact Nat.cast_nonneg _
  exact ((norm_sum_le ..).trans (sum_le_sum fun x _ ↦ small x)).trans_eq (by simp [residueSize];ring)

/-- A nonconstant phase of degree at most two saves a square root on an
affine line after any given finite set of punctures. -/
theorem punctured_bound (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (A B Z : k) (nonconstant : A≠0 ∨ B≠0) (cut : Finset k) :
    ‖∑ r : k,if r∉cut then ψ (A*r^2+B*r+Z) else 0‖ ≤ Real.sqrt (residueSize k)+cut.card := by
  let f (r : k) := ψ (A*r^2+B*r+Z)
  have full : ‖∑ r : k,f r‖≤Real.sqrt (residueSize k) := by
    simp only [f,AddChar.map_add_eq_mul (ψ:=ψ) (x:=_) (y:=Z),←sum_mul,norm_mul,AddChar.norm_apply,mul_one]
    by_cases na : A=0
    · have nb := nonconstant.resolve_left (not_not.mpr na)
      simp [na,linearOrthogonality ψ nt,nb]
    · rw [completeSquare ψ odd A B na,norm_mul,AddChar.norm_apply,one_mul]
      exact (gauss_norm ψ nt odd na).le
  have small : ‖∑ r ∈ cut,f r‖ ≤ cut.card := by
    simpa only [f,AddChar.norm_apply,sum_const,nsmul_eq_mul,mul_one] using norm_sum_le cut f
  have rest : (∑ r : k,if r∉cut then f r else 0)+∑ r ∈ cut,f r=∑ r : k,f r := by
    rw [←sum_filter]
    rw [show (univ.filter fun r : k ↦ r∉cut)=univ \ cut from by ext r; simp]
    exact Finset.sum_sdiff (subset_univ cut)
  change ‖∑ r : k,if r∉cut then f r else 0‖≤_
  rw [eq_sub_of_add_eq rest]
  exact (norm_sub_le ..).trans (add_le_add full small)

private theorem stationary_gauss (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (W V U C D L E x : k) (dw : D*W≠0) (nx : x≠0) (nv : V≠0) :
    ‖cutPhase ψ W V U C D L E x‖ ≤ Real.sqrt (residueSize k)+2 := by
  let A := D*W*x^3/V
  let B := C*x^2 + D*x*(U*x/V+W)+E*W*x^2/V
  let Z := L*x+E*U*x/V
  have phaseEq (r : k) : phase 0 W C D L E r x (endpoint V U W x r)= A*r^2+B*r+Z := by
    dsimp [phase,endpoint,A,B,Z]
    field_simp [nv]
    ring
  simp only [cutPhase,phaseEq]
  let cut : Finset k := {0,totalScalar V x}
  have small : cut.card≤2 := (Finset.card_insert_le 0 {totalScalar V x}).trans_eq (by simp)
  have cap := punctured_bound ψ nt odd A B Z (Or.inl (div_ne_zero (mul_ne_zero dw (pow_ne_zero _ nx)) nv)) cut
  exact (by simpa [cut,not_or] using cap : _ ≤ Real.sqrt (residueSize k)+cut.card).trans
    (add_le_add le_rfl (by exact_mod_cast small))

/-- The scalar sum at P=0 gains a square root whenever D W is nonzero. -/
theorem stationary_bound (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (W V U C D L E : k) (dw : D*W≠0) :
    ‖scalarSum ψ 0 W V U C D L E‖ ≤ residueSize k*(Real.sqrt (residueSize k)+2) := by
  rw [stationary_sum]
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ ↦ Real.sqrt (residueSize k)+2) fun x _ ↦ ?_).trans_eq ?_)
  · split_ifs with h
    · exact stationary_gauss ψ nt odd W V U C D L E x dw h.1 h.2
    · rw [norm_zero];positivity
  · simp [residueSize];ring

/-- Bound on the original doubly masked scalar piece, in its original linear
frame and for any frequency on the free z-axis. -/
theorem critical_stationary_bound {n : ℕ} (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k 6 × Vec k 4))
    (form : ∀ a s,eval (e.symm (a,s)) F=dot a (values s)) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (h l : Vec k n) (V U : k) (px : (e h).2 0=0) (py : (e h).2 1=0)
    (v : normalCovector e l=plane V U) (dw : (e h).1 3*(e h).2 3≠0) :
    ‖scalarPiece ψ F {y | values (e y).2≠0} (fun _ y b r ↦ keep (e h).2 (e y).2 b r) h l‖ ≤
      residueSize k^6*(Real.sqrt (residueSize k)+2) := by
  rw [critical_trace F e form ψ nt h l V U py v,px]
  split_ifs
  · rw [norm_mul,norm_pow,Complex.norm_natCast]
    have bound := stationary_bound ψ nt odd ((e h).2 3) V U ((e h).1 0) ((e h).1 3)
      (tangentCovector e l 0) (tangentCovector e l 3) dw
    exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq (by unfold residueSize;ring)
  · rw [norm_zero];positivity

end DimensionGrowth.SixOutputPureAxis
