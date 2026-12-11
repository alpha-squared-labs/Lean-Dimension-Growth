/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightIdentityFreePhase
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightIdentityScalar

/-! On the free regular identity branch each binary parameter fixes the sum
of the two original scalars. The pencil sum and the punctured ratio sum
then separate on the actual two endpoint opens. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.MovingEightPair
variable {k : Type} [Field k] [Fintype k]

def freeSigma (H : Poly k 2) (l : Vec k 8) (t : Vec k 2) : k := -l 2/eval t H

def freePencilSum (ψ : AddChar k ℂ) (P : Pencil k 2) (l : Vec k 8) (σ : k) (t : Vec k 2) : ℂ :=
  ∑ z : Vec k 2, ψ (σ*remainder P (freeSource t z) + dot l (Fin.append (0 : Vec k 3) (freeSource t z)))

def freeRatioSum (ψ : AddChar k ℂ) (σ L B : k) : ℂ :=
  ∑ r ∈ quadricZeroCentreRatios k, ψ (σ*(r*(1-r))*L - r*B)

private theorem freeSource_sum (f : Vec k 5 → ℂ) (support : ∀ y, y 2≠0 → f y=0) :
    ∑ y, f y = ∑ t : Vec k 2, ∑ z : Vec k 2, f (freeSource t z) := by
  let e := Fin.appendEquiv (α:=k) 2 3
  let s := Fin.consEquiv (fun _ : Fin 3 ↦ k)
  rw [←e.sum_comp f,Fintype.sum_prod_type]
  apply sum_congr rfl; intro t _
  rw [←s.sum_comp (fun Y ↦ f (e (t,Y))),Fintype.sum_prod_type]
  have only (x : k) (_ : x ∈ univ) (ne : x≠0) : (∑ z : Vec k 2, f (e (t,s (x,z))))=0 := by
    apply sum_eq_zero; intro z _
    apply support; exact ne
  rw [sum_eq_single 0 only (fun h ↦ False.elim (h (mem_univ 0)))]
  apply sum_congr rfl; intro z _
  congr 1
  change Fin.append t (Fin.cons 0 z) = freeSource t z
  funext i
  cases i using Fin.addCases (m:=2) (n:=3) with
  | left i => rw [Fin.append_left]; fin_cases i <;> rfl
  | right i => rw [Fin.append_right]; fin_cases i <;> rfl

omit [Fintype k] in
private theorem freeTerm_test (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2) (H : Poly k 2)
    (hH : H.IsHomogeneous 2) (h l : Vec k 8) (p₀ : h 3=0) (p₁ : h 4=0) (v₀ : l 0=0) (v₁ : l 1=0)
    (nw : h 5≠0) (U r : k) (nr : r≠0) (one : r≠1) (t z : Vec k 2) :
    regularTerm ψ F P 0 H h l U r (freeSource t z) = if (eval t H ≠ 0 ∧ (P.matrix t).det ≠ 0) ∧
      U/(r*(1-r))*eval t H= -l 2 then ψ (phase F P h l U r (freeSource t z)) else 0 := by
  let y := freeSource t z
  let d : Vec k 5 := back (m:=3) h
  let σ := U/(r*(1-r))
  let good := eval t H ≠ 0 ∧ (P.matrix t).det ≠ 0
  have nt : normal y=t := by funext i; fin_cases i <;> rfl
  have nleft : normal (y-r • d)=t := by funext i; fin_cases i <;> simp [normal,y,freeSource,d,back,p₀,p₁]
  have nright : normal (y+(1-r) • d)=t := by funext i; fin_cases i <;> simp [normal,y,freeSource,d,back,p₀,p₁]
  have nshift : normal d=0 := by funext i; fin_cases i <;> simp [normal,d,back,p₀,p₁]
  have op : onOpen P H (y-r • d) ∧ onOpen P H (y+(1-r) • d) ↔ good := by
    have left : (y-r • d) 2= -r*h 5 := by change (0:k)-r*h 5= -r*h 5; ring
    have right : (y+(1-r) • d) 2=(1-r)*h 5 := by change (0:k)+(1-r)*h 5 = (1-r)*h 5; ring
    simp [onOpen,nleft,nright,left,right,nr,sub_ne_zero.mpr one.symm,nw,good]
  have orig : eval (0 : Vec k 2) H=0 := by simpa using hH.eval_smul (0:k) 0
  have eqs : compatible 0 H h l U r y ↔ σ*eval t H= -l 2 := by
    have hdz (i : Fin 3) : output (0 : Fin 2 → Poly k 2) H d i=0 := by
      fin_cases i <;> simp only [output,nshift,orig] <;> simp [d,back,p₀,p₁]
    have hy : output (0 : Fin 2 → Poly k 2) H y = ![0,0,eval t H] := by
      funext i; fin_cases i <;> simp only [output,nt] <;> simp [y,freeSource]
    have dz : output 0 H d=0 := funext hdz
    change σ • output 0 H y + U • output 0 H d = -front (n:=5) l ↔ _
    rw [dz,hy,smul_zero,add_zero]
    refine ⟨fun h ↦ congrFun h 2,fun h ↦ ?_⟩
    funext i; fin_cases i <;> simp [front,v₀,v₁,h]
  change (if eval (normal y) H≠0 ∧ (P.matrix (normal y)).det≠0 then
    (if (onOpen P H (y-r • d) ∧ onOpen P H (y+(1-r) • d)) ∧ compatible 0 H h l U r y then
      ψ (phase F P h l U r y) else 0) else 0) = if good ∧ σ*eval t H= -l 2 then ψ (phase F P h l U r y) else 0
  simp only [nt,op,eqs]
  change (if good then (if good ∧ _ then _ else _) else _) = _
  by_cases a : good <;> simp [a]

variable [NeZero (2:k)] [NeZero (3:k)]

/-- Interchange the binary parameter and the two scalars, keeping every
original regular summand. No missing ratios or additional scalar factor occur. -/
theorem identitySum_free_eq {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2) (H : Poly k 2)
    (hH : H.IsHomogeneous 2) (nH : H≠0) (model : ∀ (a : Vec k 3) (y : Vec k 5),
      eval (Fin.append a y) F = dot a (output 0 H y)+remainder P y)
    (ψ : AddChar k ℂ) (h l : Vec k 8) (p₀ : h 3=0) (p₁ : h 4=0) (v₀ : l 0=0) (v₁ : l 1=0) (nw : h 5≠0) :
    identitySum ψ F P H h l = (Fintype.card k:ℂ)*∑ t : Vec k 2,
      if (eval t H≠0 ∧ (P.matrix t).det≠0) ∧ l 2≠0 then
        freeRatioSum ψ (freeSigma H l t) (freeLinearValue P h t) (dot l h) * freePencilSum ψ P l (freeSigma H l t) t
      else 0 := by
  classical
  let rs := quadricZeroCentreRatios k
  let us := univ.filter fun U : k ↦ U≠0
  let f U r y := regularTerm ψ F P 0 H h l U r y
  have ident (U : k) : directionPolynomial 0 H (movedFrequency 0 H h l U)=0 :=
    (identity_coordinates H nH h l U).mpr (by simp [p₀,p₁,v₀,v₁])
  have filterEq : univ.filter (fun U : k ↦ U≠0 ∧ directionPolynomial 0 H (movedFrequency 0 H h l U)=0)=us := by
    ext U; simp [us,ident]
  have sup (U) (hu : U ∈ us) (r) (hr : r ∈ rs) : ∑ y, f U r y = ∑ t, ∑ z, f U r (freeSource t z) := by
    obtain ⟨nr,one⟩ := (mem_filter.mp hr).2
    apply freeSource_sum
    intro y ne; by_contra nz
    exact ne (identity_scalar_coordinate ψ F P H nH h l U r y
      (div_ne_zero (mem_filter.mp hu).2 (mul_ne_zero nr (sub_ne_zero.mpr one.symm))) (ident _) nz).1
  let g (t : Vec k 2) := (eval t H≠0 ∧ (P.matrix t).det≠0) ∧ l 2≠0
  let base (t z : Vec k 2) := ψ (freeSigma H l t*remainder P (freeSource t z)+dot l (Fin.append (0 : Vec k 3) (freeSource t z)))
  let rat (t : Vec k 2) (r : k) := ψ (freeSigma H l t*(r*(1-r))*freeLinearValue P h t-r*dot l h)
  have scalar (t z : Vec k 2) (r) (hr : r ∈ rs) : ∑ U ∈ us, f U r (freeSource t z) = if g t then rat t r*base t z else 0 := by
    obtain ⟨nr,one⟩ := (mem_filter.mp hr).2
    have den : r*(1-r)≠0 := mul_ne_zero nr (sub_ne_zero.mpr one.symm)
    have val (U) := freeTerm_test ψ F P H hH h l p₀ p₁ v₀ v₁ nw U r nr one t z
    by_cases live : g t
    swap
    · rw [ite_eq_right live]
      apply sum_eq_zero; intro U hu
      rw [show f U r (freeSource t z)=_ from val U,ite_eq_right]
      rintro ⟨op,eqn⟩; apply live
      refine ⟨op,?_⟩; intro zero
      exact mul_ne_zero (div_ne_zero (mem_filter.mp hu).2 den) op.1 (by simpa [zero] using eqn)
    let σ := freeSigma H l t
    have ns : σ≠0 := div_ne_zero (neg_ne_zero.mpr live.2) live.1.1
    have chosen : σ*(r*(1-r))∈us := mem_filter.mpr ⟨mem_univ _,mul_ne_zero ns den⟩
    have solve (U : k) : U/(r*(1-r))*eval t H= -l 2 ↔ U=σ*(r*(1-r)) := by
      rw [←eq_div_iff live.1.1,div_eq_iff den]; rfl
    rw [ite_eq_left live,sum_eq_single_of_mem _ chosen]
    · rw [show f _ _ (freeSource t z)=_ from val _,ite_eq_left ⟨live.1,(solve _).mpr rfl⟩,
        freeSource_phase hom P H hH model h l p₀ p₁ t z σ r nr one,AddChar.map_add_eq_mul,mul_comm]
    · intro U _ ne
      rw [show f U _ (freeSource t z)=_ from val U]; exact ite_eq_right fun h ↦ ne ((solve U).mp h.2)
  rw [identitySum,filterEq]
  congr 1
  calc
    (∑ U ∈ us, ∑ r ∈ rs, ∑ y, f U r y) = ∑ U ∈ us, ∑ r ∈ rs, ∑ t, ∑ z, f U r (freeSource t z) :=
      sum_congr rfl fun U hu ↦ sum_congr rfl fun r hr ↦ sup U hu r hr
    _ = ∑ t, ∑ r ∈ rs, ∑ z, ∑ U ∈ us, f U r (freeSource t z) := by
      simp_rw [sum_comm (s:=rs) (t:=univ)]; rw [sum_comm];
      apply sum_congr rfl; intro t _; rw [sum_comm]; apply sum_congr rfl; intro r _; rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl; intro t _
      have group (r : k) (hr : r ∈ rs) := sum_congr rfl (fun z (_ : z∈univ) ↦ scalar t z r hr)
      rw [sum_congr rfl group]
      by_cases live : g t
      · rw [ite_eq_left live]
        simp only [ite_eq_left live,←mul_sum,←sum_mul,rat,base,rs,freeRatioSum,freePencilSum]
      · rw [ite_eq_right live]; simp only [ite_eq_right live,sum_const_zero]

end DimensionGrowth.MovingEightPair
