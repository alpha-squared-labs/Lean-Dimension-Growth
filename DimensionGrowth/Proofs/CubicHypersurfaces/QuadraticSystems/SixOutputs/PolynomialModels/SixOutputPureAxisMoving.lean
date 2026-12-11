/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisStationary

/-! When P is nonzero the exceptional endpoint is parametrised by its
weighted first coordinate t and its unshifted first coordinate x. -/
@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.SixOutputPureAxis
open SixOutputMixedFrame
variable {k : Type} [Field k]

private def first (P V t x : k) := (V+t*(x+P))/(P*x)
private def second (P V t x : k) := -(V+t*x)/(P*(x+P))
private def last (P W V U t x : k) := W*x/P+(V*W/P-U)/t
private def source (P V t x : k) : Prop :=
  t≠0 ∧ x≠0 ∧ x+P≠0 ∧ V+t*x≠0 ∧ V+t*(x+P)≠0 ∧ V+t*(2*x+P)≠0

private theorem first_second (P V t x : k) (hp : P≠0) (hx : x≠0) (hh : x+P≠0) :
    first P V t x+second P V t x=(V+t*(2*x+P))/(x*(x+P)) := by
  dsimp [first,second]
  field_simp [hp,hx,hh]
  ring

private theorem forward (P W V U b r x w : k) (hp : P≠0) (ok : allowed P W V U b r x w) :
    let t := b*x+r*(x+P)
    source P V t x ∧ first P V t x=b ∧ second P V t x=r ∧ last P W V U t x=w := by
  intro t
  obtain ⟨ns,hx,hh,nt,e₀,e₁⟩ := ok
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul ns)
  have hr := right_ne_zero_of_mul (left_ne_zero_of_mul ns)
  have hs := right_ne_zero_of_mul ns
  have fb : first P V t x=b := by
    apply (div_eq_iff (mul_ne_zero hp hx)).mpr
    dsimp [t]
    linear_combination e₀
  have fr : second P V t x=r := by
    apply (div_eq_iff (mul_ne_zero hp hh)).mpr
    dsimp [t]
    linear_combination -e₀
  have fw : last P W V U t x=w := by
    dsimp only [last]
    have eq : (W*x/P)*t+(V*W/P-U)=w*t := by
      field_simp [hp]
      dsimp [t]
      linear_combination W*e₀ - P*e₁
    field_simp [hp,show t≠0 from nt] at eq ⊢
    linear_combination eq
  refine ⟨⟨nt,hx,hh,?_,?_,?_⟩,fb,fr,fw⟩
  · intro z;apply hr;rw [←fr,second,z,neg_zero,zero_div]
  · intro z;apply hb;rw [←fb,first,z,zero_div]
  · intro z;apply hs;rw [←fb,←fr,first_second P V t x hp hx hh,z,zero_div]

private theorem backward (P W V U t x : k) (hp : P≠0) (ok : source P V t x) :
    let b := first P V t x
    let r := second P V t x
    let w := last P W V U t x
    allowed P W V U b r x w ∧ b*x+r*(x+P)=t := by
  intro b r w
  obtain ⟨ht,hx,hh,nr,nb,ns⟩ := ok
  have hb : b≠0 := div_ne_zero nb (mul_ne_zero hp hx)
  have hr : r≠0 := div_ne_zero (neg_ne_zero.mpr nr) (mul_ne_zero hp hh)
  have hs : b+r≠0 := (first_second P V t x hp hx hh) ▸ div_ne_zero ns (mul_ne_zero hx hh)
  have bt : b*x=(V+t*(x+P))/P := by dsimp [b,first];field_simp [hp,hx]
  have rt : r*(x+P)= -(V+t*x)/P := by dsimp [r,second];field_simp [hp,hh]
  have t' : b*x+r*(x+P)=t := by rw [bt,rt];field_simp [hp];ring
  refine ⟨⟨mul_ne_zero (mul_ne_zero hb hr) hs,hx,hh,t' ▸ ht,?_,?_⟩,t'⟩
  · rw [pow_two,pow_two,←mul_assoc,←mul_assoc,bt,rt]
    field_simp [hp]
    ring
  · rw [bt,rt]
    dsimp [w,last]
    field_simp [hp,ht]
    ring

def offset (P W V U : k) := V*W/P-U
def quadraticFactor (P W C D : k) := C+D*W/P
def linearFactor (P W V U C D L E : k) :=
  L+E*W/P-V*quadraticFactor P W C D/P-D*offset P W V U/P

private theorem moving_phase (P W V U C D L E t x : k) (hp : P≠0) (ht : t≠0) (hh : x+P≠0) :
    phase P W C D L E (second P V t x) x (last P W V U t x) =
      -(t/P)*quadraticFactor P W C D*x*(x+P) + linearFactor P W V U C D L E*x +
        (E-V*D/P)*offset P W V U/t-V*quadraticFactor P W C D := by
  dsimp [phase,second,last,quadraticFactor,linearFactor,offset]
  field_simp [hp,ht,hh]
  ring

variable [Fintype k]

private theorem moving_sum (ψ : AddChar k ℂ) (P W V U C D L E : k) (hp : P≠0) :
    scalarSum ψ P W V U C D L E = ∑ t : k,∑ x : k,if source P V t x then
      ψ (phase P W C D L E (second P V t x) x (last P W V U t x)) else 0 := by
  let S := univ.filter (fun a : k × k × k × k ↦ allowed P W V U a.1 a.2.1 a.2.2.1 a.2.2.2)
  let T := univ.filter (fun a : k × k ↦ source P V a.1 a.2)
  let F (a : k × k × k × k) := ψ (phase P W C D L E a.2.1 a.2.2.1 a.2.2.2)
  let G (a : k × k) := ψ (phase P W C D L E (second P V a.1 a.2) a.2 (last P W V U a.1 a.2))
  have eq : ∑ a∈S,F a=∑ a∈T,G a := by
    apply sum_bij' (fun a _ ↦ (a.1*a.2.2.1+a.2.1*(a.2.2.1+P),a.2.2.1))
      (fun a _ ↦ (first P V a.1 a.2,second P V a.1 a.2,a.2,last P W V U a.1 a.2))
    · rintro ⟨b,r,x,w⟩ h
      exact mem_filter.mpr ⟨mem_univ _,(forward P W V U b r x w hp (mem_filter.mp h).2).1⟩
    · rintro ⟨t,x⟩ h
      exact mem_filter.mpr ⟨mem_univ _,(backward P W V U t x hp (mem_filter.mp h).2).1⟩
    · rintro ⟨b,r,x,w⟩ h
      obtain ⟨_,hb,hr,hw⟩ := forward P W V U b r x w hp (mem_filter.mp h).2
      simp only [hb,hr,hw]
    · rintro ⟨t,x⟩ h
      exact Prod.ext (backward P W V U t x hp (mem_filter.mp h).2).2 rfl
    · rintro ⟨b,r,x,w⟩ h
      obtain ⟨_,_,hr,hw⟩ := forward P W V U b r x w hp (mem_filter.mp h).2
      dsimp [F,G]
      rw [hr,hw]
  simpa only [S,T,F,G,sum_filter,Fintype.sum_prod_type,scalarSum] using eq

private def holes (P V t : k) : Finset k := {0,-P,-V/t,-(V+t*P)/t,-(V+t*P)/(2*t)}

omit [Fintype k] in
private theorem linear_exclusion (a b x : k) (ha : a≠0) : b+a*x≠0 ↔ x≠ -b/a := by
  apply not_congr
  rw [eq_div_iff ha]
  constructor <;> intro h <;> linear_combination h

omit [Fintype k] in
private theorem source_iff (P V t x : k) (nt : t≠0) (odd : ringChar k≠2) :
    source P V t x ↔ x∉holes P V t := by
  have a : V+t*(x+P)=(V+t*P)+t*x := by ring
  have b : V+t*(2*x+P)=(V+t*P)+(2*t)*x := by ring
  simp only [source,nt,not_false_eq_true,true_and,holes,mem_insert,mem_singleton,not_or,a,b,linear_exclusion t _ _ nt,
    linear_exclusion (2*t) _ _ (mul_ne_zero (Ring.two_ne_zero odd) nt),ne_eq,add_eq_zero_iff_eq_neg]

private theorem moving_slice (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (P W V U C D L E t : k) (hp : P≠0)
    (nonconstant : quadraticFactor P W C D≠0 ∨ linearFactor P W V U C D L E≠0) :
    ‖∑ x : k,if source P V t x then ψ (phase P W C D L E (second P V t x) x (last P W V U t x)) else 0‖
      ≤ Real.sqrt (residueSize k)+5 := by
  by_cases ht : t=0
  · subst t;simp [source];positivity
  let a := -(t/P)*quadraticFactor P W C D
  let b := a*P+linearFactor P W V U C D L E
  let c := (E-V*D/P)*offset P W V U/t-V*quadraticFactor P W C D
  have active : a≠0 ∨ b≠0 := by
    rcases nonconstant with u | u
    · exact Or.inl (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero ht hp)) u)
    · by_cases ha : a=0
      · right;simpa [b,ha] using u
      · exact Or.inl ha
  have pchange (x : k) : (if source P V t x then ψ (phase P W C D L E (second P V t x) x (last P W V U t x)) else 0) =
      if x∉holes P V t then ψ (a*x^2+b*x+c) else 0 := by
    by_cases h : source P V t x
    · rw [ite_eq_left h,ite_eq_left ((source_iff P V t x ht odd).mp h),moving_phase P W V U C D L E t x hp ht h.2.2.1]
      congr 1;dsimp only [a,b,c];ring
    · simp [h,mt (source_iff P V t x ht odd).mpr h]
  have small : (holes P V t).card≤5 :=
    (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans (Nat.succ_le_succ Finset.card_le_three)))
  simp_rw [pchange]
  exact (punctured_bound ψ nt odd a b c active _).trans (add_le_add le_rfl (by exact_mod_cast small))

/-- For a moving endpoint the scalar sum gains a square root off two
explicit coefficient equations. -/
theorem moving_bound (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (P W V U C D L E : k) (hp : P≠0)
    (nonconstant : quadraticFactor P W C D≠0 ∨ linearFactor P W V U C D L E≠0) :
    ‖scalarSum ψ P W V U C D L E‖ ≤ residueSize k*(Real.sqrt (residueSize k)+5) := by
  rw [moving_sum ψ P W V U C D L E hp]
  exact ((norm_sum_le ..).trans (sum_le_sum fun t _ ↦ moving_slice ψ nt odd P W V U C D L E t hp nonconstant)).trans_eq
    (by simp [residueSize];ring)

/-- Each pair of residue coordinates contributes at most one masked term
in both endpoint parametrisations, including totally flat phases. -/
theorem critical_trivial_bound {n : ℕ} (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k 6 × Vec k 4))
    (form : ∀ a s,eval (e.symm (a,s)) F=dot a (values s)) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h l : Vec k n) (V U : k) (py : (e h).2 1=0) (v : normalCovector e l=plane V U) :
    ‖scalarPiece ψ F {y | values (e y).2≠0} (fun _ y b r ↦ keep (e h).2 (e y).2 b r) h l‖ ≤
      residueSize k^7 := by
  rw [critical_trace F e form ψ nt h l V U py v]
  split_ifs
  · rw [norm_mul,norm_pow,Complex.norm_natCast]
    let p := (e h).2
    let d := (e h).1
    let m := tangentCovector e l
    have bound : ‖scalarSum ψ (p 0) (p 3) V U (d 0) (d 3) (m 0) (m 3)‖≤residueSize k^2 := by
      by_cases h₀ : p 0=0
      · rw [h₀];exact stationary_trivial ..
      · rw [moving_sum ψ _ _ _ _ _ _ _ _ h₀]
        exact ((norm_sum_le ..).trans (sum_le_sum fun t _ ↦ masked_line_bound ψ _ _)).trans_eq (by simp [residueSize];ring)
    exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq (by unfold residueSize;ring)
  · rw [norm_zero];unfold residueSize;positivity

/-- Bound on the original paired trace at a moving exceptional endpoint. -/
theorem critical_moving_bound {n : ℕ} (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k 6 × Vec k 4))
    (form : ∀ a s,eval (e.symm (a,s)) F=dot a (values s)) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (h l : Vec k n) (V U : k) (hp : (e h).2 0≠0) (py : (e h).2 1=0)
    (v : normalCovector e l=plane V U)
    (nonconstant : quadraticFactor ((e h).2 0) ((e h).2 3) ((e h).1 0) ((e h).1 3) ≠ 0 ∨
      linearFactor ((e h).2 0) ((e h).2 3) V U ((e h).1 0) ((e h).1 3) (tangentCovector e l 0) (tangentCovector e l 3) ≠ 0) :
    ‖scalarPiece ψ F {y | values (e y).2≠0} (fun _ y b r ↦ keep (e h).2 (e y).2 b r) h l‖ ≤
      residueSize k^6*(Real.sqrt (residueSize k)+5) := by
  rw [critical_trace F e form ψ nt h l V U py v]
  split_ifs
  · rw [norm_mul,norm_pow,Complex.norm_natCast]
    have bound := moving_bound ψ nt odd ((e h).2 0) ((e h).2 3) V U ((e h).1 0) ((e h).1 3)
      (tangentCovector e l 0) (tangentCovector e l 3) hp nonconstant
    exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq (by unfold residueSize;ring)
  · rw [norm_zero];positivity

end DimensionGrowth.SixOutputPureAxis
