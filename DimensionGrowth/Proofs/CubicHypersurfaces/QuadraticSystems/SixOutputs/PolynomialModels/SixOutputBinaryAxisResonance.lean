/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisCritical

/-! In the six-output standard frame the binary residual has a linear phase
on the degenerate z-lines. A nonzero z-frequency retains at most one partner
for each first scalar, with both endpoint masks imposed. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.SixOutputBinaryAxis
open SixOutputMixedFrame
variable {k : Type} [Field k]

def residual (c₂ c₃ c₄ : k) (s : Vec k 4) : k :=
  c₂*s 2^2*s 3+c₃*s 2*s 3^2+c₄*s 3^3

/-- The exceptional nonzero centre has vanishing y and w. -/
def keep (p s : Vec k 4) (b r : k) : Prop :=
  SixOutputPureAxis.keep p s b r ∧ (s+(r/(b+r)) • p) 3=0

def coefficient (c₂ c₃ P W ξ b r : k) : k :=
  ξ+(b*r/(b+r))*(2*c₂*P*W+c₃*W^2)

def endpointW (W b r : k) : k := -(r/(b+r))*W

def point (x z w : k) : Vec k 4 := ![x,0,z,w]

def sliceMask (p : Vec k 4) (v : Vec k 6) (b r : k) (s : Vec k 4) : Prop :=
  ((values s≠0 ∧ values (s+p)≠0) ∧ keep p s b r) ∧ b • values s+r • values (s+p)= -v

def allowed (p : Vec k 4) (v : Vec k 6) (b r x : k) : Prop :=
  sliceMask p v b r (point x 0 (endpointW (p 3) b r))

private theorem sameValues (x z w : k) (d : Vec k 4) (dy : d 1=0) :
    values (point x z w+d)=values (point x 0 w+d) := by
  funext i; fin_cases i <;> simp [values,point,dy]

private theorem hit (p : Vec k 4) (py : p 1=0) (v : Vec k 6) (b r x y z w : k) :
    sliceMask p v b r ![x,y,z,w] ↔ y=0 ∧ w=endpointW (p 3) b r ∧ allowed p v b r x := by
  have cy : (![x,y,z,w]+(r/(b+r)) • p) 1=y := by simp [py]
  have cw : (![x,y,z,w]+(r/(b+r)) • p) 3=0 ↔ w=endpointW (p 3) b r := by
    change w+_ = 0 ↔ w= -_ * _
    rw [add_eq_zero_iff_eq_neg,neg_mul]
    rfl
  have atPoint (w : k) : sliceMask p v b r (point x z w) ↔ sliceMask p v b r (point x 0 w) := by
    have base := sameValues x z w (0 : Vec k 4) rfl
    simp only [add_zero] at base
    simp only [sliceMask,keep,SixOutputPureAxis.keep,base,sameValues x z w p py,
      sameValues x z w ((r/(b+r)) • p) (by simp [py]),Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  constructor
  · intro h
    have hy := cy ▸ h.1.2.1.2.2
    have hw := cw.mp h.1.2.2
    subst y;subst w
    exact ⟨rfl,rfl,(atPoint _).mp h⟩
  · rintro ⟨rfl,rfl,h⟩
    exact (atPoint _).mpr h

def exponent (c₂ c₃ c₄ : k) (p : Vec k 4) (d : Vec k 6) (l : Vec k 4)
    (b r : k) (s : Vec k 4) : k :=
  b*residual c₂ c₃ c₄ s+r*(dot d (values (s+p))+residual c₂ c₃ c₄ (s+p))+dot l s

/-- The coefficient is independent of both the remaining endpoint coordinate
and the free parameter along the line. -/
theorem phase_onLine (c₂ c₃ c₄ : k) (p : Vec k 4) (py : p 1=0) (d : Vec k 6) (l : Vec k 4)
    (b r x z : k) (ns : b+r≠0) :
    let w := endpointW (p 3) b r
    exponent c₂ c₃ c₄ p d l b r (point x z w) =
      exponent c₂ c₃ c₄ p d l b r (point x 0 w)+coefficient c₂ c₃ (p 2) (p 3) (l 2) b r*z := by
  intro w
  simp only [exponent,sameValues x z w p py]
  simp [residual,point,coefficient,w,endpointW,dot,Fin.sum_univ_succ]
  field_simp [ns]
  ring

private theorem scalar_unique (A ξ b r r' : k) (hξ : ξ≠0)
    (h : b+r≠0) (h' : b+r'≠0)
    (z : ξ+b*r/(b+r)*A=0) (z' : ξ+b*r'/(b+r')*A=0) : r=r' := by
  field_simp [h] at z
  field_simp [h'] at z'
  by_cases hb : b=0
  · subst b
    have : ξ*r=0 := by linear_combination z
    exact False.elim ((mul_ne_zero hξ (by simpa using h)) this)
  · apply sub_eq_zero.mp
    apply mul_left_cancel₀ (mul_ne_zero hξ hb)
    change ξ*b*(r-r')=ξ*b*0
    linear_combination r*z' - r'*z

/-- Nonzero z-frequency makes the resonant scalar partner unique. -/
theorem partner_unique (c₂ c₃ P W ξ b r r' : k) (hξ : ξ≠0)
    (h : b+r≠0) (h' : b+r'≠0)
    (z : coefficient c₂ c₃ P W ξ b r=0) (z' : coefficient c₂ c₃ P W ξ b r'=0) : r=r' :=
  scalar_unique _ ξ b r r' hξ h h' z z'

/-- The second surviving output equation gives a further scalar resonance
at a degenerate centre; the other four output frequencies vanish. -/
theorem allowed_output (p : Vec k 4) (py : p 1=0) (v : Vec k 6) (b r x : k)
    (h : allowed p v b r x) :
    v 3+b*r/(b+r)*(p 0*p 3)=0 ∧ v=SixOutputPureAxis.plane (v 0) (v 3) := by
  have ns : b+r≠0 := right_ne_zero_of_mul h.1.2.1.1
  have out := h.2
  constructor
  · have fourth := congrFun out 3
    change b*(x*endpointW (p 3) b r)+r*((x+p 0)*(endpointW (p 3) b r+p 3))= -v 3 at fourth
    dsimp [endpointW] at fourth
    field_simp [ns] at fourth ⊢
    linear_combination fourth
  · funext j
    have eq := congrFun out j
    fin_cases j <;> first | rfl | simpa [point,values,py,SixOutputPureAxis.plane,eq_comm] using eq

variable [Fintype k]

private def pack : k × k × k × k ≃ Vec k 4 where
  toFun t := ![t.1,t.2.1,t.2.2.2,t.2.2.1]
  invFun s := (s 0,s 1,s 3,s 2)
  left_inv := by rintro ⟨x,y,w,z⟩;rfl
  right_inv := by intro s;funext i;fin_cases i <;> rfl

/-- The actual doubly masked sum over the original endpoint coordinates,
at fixed scalars. A nonresonant pair contributes zero before taking norms. -/
theorem slice_trace (ψ : AddChar k ℂ) (nt : ψ≠1) (c₂ c₃ c₄ : k) (p : Vec k 4) (py : p 1=0)
    (d v : Vec k 6) (l : Vec k 4) (b r : k) :
    (∑ s : Vec k 4,if sliceMask p v b r s then ψ (exponent c₂ c₃ c₄ p d l b r s) else 0) =
      (if coefficient c₂ c₃ (p 2) (p 3) (l 2) b r=0 then (Fintype.card k : ℂ) else 0) *
      ∑ x : k,if allowed p v b r x then ψ (exponent c₂ c₃ c₄ p d l b r (point x 0 (endpointW (p 3) b r))) else 0 := by
  let w₀ := endpointW (p 3) b r
  let L := coefficient c₂ c₃ (p 2) (p 3) (l 2) b r
  let T := exponent c₂ c₃ c₄ p d l b r
  have ortho : (∑ z : k,ψ (L*z))=if L=0 then (Fintype.card k : ℂ) else 0 := by
    simpa only [mul_comm L,Nat.cast_ite,Nat.cast_zero] using AddChar.sum_mulShift L (AddChar.IsPrimitive.of_ne_one nt)
  have line (x y w : k) :
      (∑ z : k,if sliceMask p v b r ![x,y,z,w] then ψ (T ![x,y,z,w]) else 0) =
        if y=0 then (if w=w₀ then (if allowed p v b r x then ψ (T (point x 0 w₀)) else 0) *
          (if L=0 then (Fintype.card k : ℂ) else 0) else 0) else 0 := by
    by_cases hy : y=0
    · subst y
      by_cases hw : w=w₀
      · subst w
        by_cases h : allowed p v b r x
        · have ns := right_ne_zero_of_mul h.1.2.1.1
          have kept (z : k) : sliceMask p v b r ![x,0,z,w₀] := (hit p py v b r x 0 z w₀).mpr ⟨rfl,rfl,h⟩
          simp only [kept,h,ite_true]
          change (∑ z : k,ψ (T (point x z w₀)))=_
          rw [←ortho,Finset.mul_sum]
          apply sum_congr rfl; intro z _
          exact (congrArg ψ (phase_onLine c₂ c₃ c₄ p py d l b r x z ns)).trans (ψ.map_add_eq_mul _ _)
        · simp [hit p py,h,w₀]
      · simp [hit p py,hw,show w≠endpointW (p 3) b r from hw]
    · simp [hit p py,hy]
  rw [←pack.sum_comp]
  simp only [Fintype.sum_prod_type]
  change (∑ x : k,∑ y : k,∑ w : k,∑ z : k,if sliceMask p v b r ![x,y,z,w] then ψ (T ![x,y,z,w]) else 0)=_
  by_cases hz : L=0
  · simp [line,sum_ite_irrel,hz,show coefficient c₂ c₃ (p 2) (p 3) (l 2) b r=0 from hz,Finset.mul_sum]
    apply sum_congr rfl;intro x _
    split_ifs <;> simp [mul_comm,T,w₀]
  · simp [line,hz,show coefficient c₂ c₃ (p 2) (p 3) (l 2) b r≠0 from hz]

private theorem allowed_card (p : Vec k 4) (v : Vec k 6) (b r : k) :
    (univ.filter (allowed p v b r)).card≤2 := by
  let S := univ.filter (allowed p v b r)
  by_cases h : S.Nonempty
  · obtain ⟨a,ha⟩ := h
    have yes : allowed p v b r a := (mem_filter.mp ha).2
    have ns : b+r≠0 := right_ne_zero_of_mul yes.1.2.1.1
    have quadratic (x : k) (hx : x∈S) : b*x^2+r*(x+p 0)^2= -v 0 :=
      congrFun (show allowed p v b r x from (mem_filter.mp hx).2).2 0
    let other := -(2*r*p 0)/(b+r)-a
    have sub : S⊆{a,other} := by
      intro x hx
      have factor : (x-a)*((b+r)*(x+a)+2*r*p 0)=0 := by linear_combination quadratic x hx - quadratic a ha
      rcases mul_eq_zero.mp factor with h|h
      · simp [sub_eq_zero.mp h]
      · have eq : x+a= -(2*r*p 0)/(b+r) := (eq_div_iff ns).mpr (by linear_combination h)
        exact mem_insert_of_mem (mem_singleton.mpr (eq_sub_of_add_eq eq))
    exact (card_le_card sub).trans (card_le_two)
  · rw [show univ.filter (allowed p v b r)=∅ from not_nonempty_iff_eq_empty.mp h];simp

private theorem base_sum_bound (p : Vec k 4) (v : Vec k 6) (b r : k) (ψ : AddChar k ℂ) (Z : k → k) :
    ‖∑ x : k,if allowed p v b r x then ψ (Z x) else 0‖≤2 := by
  rw [←sum_filter]
  refine (norm_sum_le ..).trans ?_
  simp only [AddChar.norm_apply,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast allowed_card p v b r

private theorem scalar_bound (ψ : AddChar k ℂ) (c₂ c₃ c₄ : k) (p : Vec k 4)
    (d v : Vec k 6) (l : Vec k 4) (py : p 1=0) (nonzero : l 2≠0 ∨ v 3≠0 ∨ p 0*p 3≠0) (b : k) :
    ‖∑ r : k,(if coefficient c₂ c₃ (p 2) (p 3) (l 2) b r=0 then (Fintype.card k : ℂ) else 0) *
      ∑ x : k,if allowed p v b r x then ψ (exponent c₂ c₃ c₄ p d l b r (point x 0 (endpointW (p 3) b r))) else 0‖
      ≤ 2*residueSize k := by
  let L (r : k) := coefficient c₂ c₃ (p 2) (p 3) (l 2) b r
  let Y (r x : k) := ψ (exponent c₂ c₃ c₄ p d l b r (point x 0 (endpointW (p 3) b r)))
  let R := univ.filter (fun r : k ↦ L r=0 ∧ ∃ x,allowed p v b r x)
  have unique : R.card≤1 := by
    apply Finset.card_le_one.mpr
    intro r hr r' hr'
    obtain ⟨hz,x,hx⟩ := (mem_filter.mp hr).2
    obtain ⟨hz',x',hx'⟩ := (mem_filter.mp hr').2
    have ns := right_ne_zero_of_mul hx.1.2.1.1
    have ns' := right_ne_zero_of_mul hx'.1.2.1.1
    rcases nonzero with nl|nv|np
    · exact partner_unique c₂ c₃ _ _ _ b r r' nl ns ns' hz hz'
    · exact scalar_unique _ _ b r r' nv ns ns' (allowed_output p py v b r x hx).1
        (allowed_output p py v b r' x' hx').1
    · have nz := mul_ne_zero (div_ne_zero (left_ne_zero_of_mul hx.1.2.1.1) ns) np
      have nv : v 3≠0 := by
        intro h
        exact nz (by simpa only [h,zero_add] using (allowed_output p py v b r x hx).1)
      exact scalar_unique _ _ b r r' nv ns ns' (allowed_output p py v b r x hx).1
        (allowed_output p py v b r' x' hx').1
  let S (r : k) := univ.filter (allowed p v b r)
  have cut (r : k) : (if L r=0 then (Fintype.card k : ℂ) else 0)*(∑ x : k,if allowed p v b r x then Y r x else 0)=
      if r∈R then (Fintype.card k : ℂ)*∑ x∈S r,Y r x else 0 := by
    by_cases ex : ∃ x,allowed p v b r x
    · by_cases hz : L r=0 <;> simp [R,ex,S,sum_filter,hz]
    · have no (x : k) : ¬allowed p v b r x := fun h ↦ ex ⟨x,h⟩
      simp [R,no]
  change ‖∑ r : k,(if L r=0 then _ else 0)*∑ x : k,if allowed p v b r x then Y r x else 0‖≤_
  simp_rw [cut]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  have small (r : k) : ‖∑ x∈S r,Y r x‖≤2 := by
    exact (norm_sum_le ..).trans (by simp only [Y,AddChar.norm_apply,sum_const,nsmul_eq_mul,mul_one];exact_mod_cast allowed_card p v b r)
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ ↦ 2*residueSize k) fun r _ ↦ ?_).trans ?_)
  · rw [norm_mul,Complex.norm_natCast,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (small r) (Nat.cast_nonneg _)
  · simp only [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (show (R.card:ℝ)≤1 by exact_mod_cast unique) (show (0:ℝ)≤2*residueSize k by unfold residueSize;positivity)).trans_eq (one_mul _)

private theorem same_indicator {P : Prop} {d e : Decidable P} (a : ℂ) :
    @ite ℂ P d a 0=@ite ℂ P e a 0 := by rw [Subsingleton.elim d e]

/-- Orthogonality in the six free coordinates expresses the original masked
trace as a sum of the actual finite-field slices. -/
theorem raw_trace {n : ℕ} (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k 6 × Vec k 4))
    (c₂ c₃ c₄ : k) (form : ∀ a s,eval (e.symm (a,s)) F=dot a (values s)+residual c₂ c₃ c₄ s)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k n) :
    scalarPiece ψ F {y | values (e y).2≠0} (fun _ y b r ↦ keep (e h).2 (e y).2 b r) h l =
      (Fintype.card k : ℂ)⁻¹^2*(Fintype.card k : ℂ)^6*∑ b : k,∑ r : k,∑ s : Vec k 4,
        if sliceMask (e h).2 (normalCovector e l) b r s then
          ψ (exponent c₂ c₃ c₄ (e h).2 (e h).1 (tangentCovector e l) b r s) else 0 := by
  refine (normalPair_sumCoordinatesOnWhere F e {s | values s≠0} values (residual c₂ c₃ c₄) form ψ nt h l
    (keep (e h).2)).trans ?_
  apply congrArg (fun z : ℂ ↦ (Fintype.card k : ℂ)⁻¹^2*(Fintype.card k : ℂ)^6*z)
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
  simp only [Set.mem_ofPred_eq,sliceMask,exponent]
  exact same_indicator _

/-- Either of the two resonance equations bounds the degenerate part of
the original doubly masked trace by twice the sixth power of q. -/
theorem degenerate_bound {n : ℕ} (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k 6 × Vec k 4))
    (c₂ c₃ c₄ : k) (form : ∀ a s,eval (e.symm (a,s)) F=dot a (values s)+residual c₂ c₃ c₄ s)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k n) (py : (e h).2 1=0) (nonzero : tangentCovector e l 2≠0 ∨ normalCovector e l 3≠0 ∨ (e h).2 0*(e h).2 3≠0) :
    ‖scalarPiece ψ F {y | values (e y).2≠0} (fun _ y b r ↦ keep (e h).2 (e y).2 b r) h l‖≤2*residueSize k^6 := by
  let p := (e h).2
  let d := (e h).1
  let v := normalCovector e l
  let m := tangentCovector e l
  let q := residueSize k
  let T (b r : k) := ∑ s : Vec k 4,if sliceMask p v b r s then ψ (exponent c₂ c₃ c₄ p d m b r s) else 0
  have fixed (b : k) : ‖∑ r : k,T b r‖≤2*q := by
    simp only [T,slice_trace ψ nt c₂ c₃ c₄ p py d v m]
    exact scalar_bound ψ c₂ c₃ c₄ p d v m py nonzero b
  have total : ‖∑ b : k,∑ r : k,T b r‖≤q*(2*q) :=
    (norm_sum_le ..).trans ((sum_le_sum (fun b _ ↦ fixed b)).trans_eq (by simp [q,residueSize]))
  rw [raw_trace F e c₂ c₃ c₄ form ψ nt h l,norm_mul,norm_mul,norm_pow,norm_inv,norm_pow,Complex.norm_natCast]
  change q⁻¹^2*q^6*‖∑ b : k,∑ r : k,T b r‖≤2*q^6
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  exact (mul_le_mul_of_nonneg_left total (by positivity)).trans_eq (by field_simp)

/-- Without any frequency exclusion there are at most two surviving
z-lines for each scalar pair. -/
theorem degenerate_uniform_bound {n : ℕ} (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k 6 × Vec k 4))
    (c₂ c₃ c₄ : k) (form : ∀ a s,eval (e.symm (a,s)) F=dot a (values s)+residual c₂ c₃ c₄ s)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k n) (py : (e h).2 1=0) :
    ‖scalarPiece ψ F {y | values (e y).2≠0} (fun _ y b r ↦ keep (e h).2 (e y).2 b r) h l‖≤2*residueSize k^7 := by
  let p := (e h).2
  let d := (e h).1
  let v := normalCovector e l
  let m := tangentCovector e l
  let q := residueSize k
  let T (b r : k) := ∑ s : Vec k 4,if sliceMask p v b r s then ψ (exponent c₂ c₃ c₄ p d m b r s) else 0
  have bound (b r : k) : ‖T b r‖≤q*2 := by
    rw [show T b r=_ from slice_trace ψ nt c₂ c₃ c₄ p py d v m b r,norm_mul]
    split_ifs
    · rw [Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (base_sum_bound p v b r ψ _) (Nat.cast_nonneg _)
    · rw [norm_zero,zero_mul]; unfold q residueSize;positivity
  have inner (b : k) : ‖∑ r : k,T b r‖≤q*(q*2) :=
    (norm_sum_le ..).trans ((sum_le_sum (fun r _ ↦ bound b r)).trans_eq (by simp [q,residueSize]))
  have total : ‖∑ b : k,∑ r : k,T b r‖≤q*(q*(q*2)) :=
    (norm_sum_le ..).trans ((sum_le_sum (fun b _ ↦ inner b)).trans_eq (by simp [q,residueSize]))
  rw [raw_trace F e c₂ c₃ c₄ form ψ nt h l,norm_mul,norm_mul,norm_pow,norm_inv,norm_pow,Complex.norm_natCast]
  change q⁻¹^2*q^6*‖∑ b : k,∑ r : k,T b r‖≤2*q^7
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  exact (mul_le_mul_of_nonneg_left total (by positivity)).trans_eq (by field_simp)

/-- Every contribution outside the two-coordinate output-frequency plane is
exactly zero, including at zero z-frequency. -/
theorem degenerate_zero_off_plane {n : ℕ} (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k 6 × Vec k 4))
    (c₂ c₃ c₄ : k) (form : ∀ a s,eval (e.symm (a,s)) F=dot a (values s)+residual c₂ c₃ c₄ s)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k n) (py : (e h).2 1=0)
    (off : normalCovector e l≠SixOutputPureAxis.plane (normalCovector e l 0) (normalCovector e l 3)) :
    scalarPiece ψ F {y | values (e y).2≠0} (fun _ y b r ↦ keep (e h).2 (e y).2 b r) h l=0 := by
  have no (b r x : k) : ¬allowed (e h).2 (normalCovector e l) b r x :=
    fun h ↦ off (allowed_output _ py _ _ _ _ h).2
  rw [raw_trace F e c₂ c₃ c₄ form ψ nt h l]
  simp only [slice_trace ψ nt c₂ c₃ c₄ _ py,no,ite_false,sum_const_zero,mul_zero]

end DimensionGrowth.SixOutputBinaryAxis
