/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryExceptionalChart

/-! The deleted-axis chart of a rank-one ternary projection. On an axial
shift, both endpoint masks say that the binary part of the point is nonzero.
The two remaining parameters are a nonzero scale and the fraction of the
right scalar in the sum of the two scalars. -/

@[expose] public noncomputable section
open Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

def squareAxis {R : Type} [CommRing R] (a : R) : Vec R 3 := ![0,0,a]

def squareAxisPoint (U : Vec k 3) (a s t : k) : Vec k 3 :=
  ![s*U 0,s*U 1,s*U 2-a*t]

def squareAxisLift (U : Vec k 3) (a μ s t : k) : Vec k (3+2) :=
  Fin.append (squareAxisPoint U a s t) ![-μ*(1-t)/s^2,-μ*t/s^2]

def squareAxisOpen (s t : k) : Prop := s≠0 ∧ t≠0 ∧ t≠1

private theorem axisBinary_ne (x : Vec k 3) : ternarySquareCentreMap x≠0 ↔ x 0≠0 ∨ x 1≠0 := by
  constructor
  · intro nz
    by_contra! h
    exact nz (funext fun i ↦ by fin_cases i <;> simp [ternarySquareCentreMap,h.1,h.2])
  · rintro (nx|ny) zero
    · exact pow_ne_zero 2 nx (congrFun zero 0)
    · exact pow_ne_zero 2 ny (congrFun zero 2)

private theorem axis_eq (H : NormalForms k 3 5) (model : ∀ x,H.mapValue x=ternarySquareCentreMap x)
    (a : k) (v : Vec k 5) (x : Vec k 3) (b r : k) :
    Fin.append x ![b,r]∈twoEndpointFiber H (squareAxis a) v ↔
      b*r*(b+r)≠0 ∧ (x 0≠0 ∨ x 1≠0) ∧ b • ternarySquareCentreMap x+r • ternarySquareCentreMap (x+squareAxis a)= -v := by
  change (back _ 0*back _ 1*(back _ 0+back _ 1)≠0 ∧ H.mapValue (front _)≠0 ∧ H.mapValue (front _+_)≠0 ∧ _) ↔ _
  simp only [show front (Fin.append x ![b,r])=x from funext (Fin.append_left x ![b,r]),
    show back (Fin.append x ![b,r])=![b,r] from funext (Fin.append_right x ![b,r]),model,axisBinary_ne,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Pi.add_apply,squareAxis,add_zero,and_self_left]

omit [Field k] in
private theorem axisParts (z : Vec k (3+2)) : Fin.append (front z) ![back z 0,back z 1]=z := by
  rw [show (![back (m:=3) z 0,back (m:=3) z 1] : Vec k 2)=back z from funext fun i ↦ by fin_cases i <;> rfl]
  exact Fin.append_castAdd_natAdd

private theorem squareAxisLift_valid (H : NormalForms k 3 5) (model : ∀ x,H.mapValue x=ternarySquareCentreMap x)
    (U : Vec k 3) (unit : U 0=1 ∨ U 1=1) (a μ : k) (nm : μ≠0) (s t : k) (op : squareAxisOpen s t) :
    squareAxisLift U a μ s t∈twoEndpointFiber H (squareAxis a) (μ • ternarySquareCentreMap U) := by
  obtain ⟨ns,nt,no⟩ := op
  apply (axis_eq H model ..).mpr
  have sum : -μ*(1-t)/s^2+ -μ*t/s^2= -μ/s^2 := by ring
  refine ⟨?_,?_,?_⟩
  · rw [sum]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr nm) (sub_ne_zero.mpr no.symm)) (pow_ne_zero 2 ns))
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr nm) nt) (pow_ne_zero 2 ns))) (div_ne_zero (neg_ne_zero.mpr nm) (pow_ne_zero 2 ns))
  · rcases unit with h|h
    · exact Or.inl (by simpa [squareAxisPoint,h] using ns)
    · exact Or.inr (by simpa [squareAxisPoint,h] using ns)
  · funext i;fin_cases i <;> simp [ternarySquareCentreMap,squareAxisPoint,squareAxis] <;> field_simp <;> ring

private theorem axisScale (x y z m n h a b r μ : k) (nm : μ≠0) (σ : b+r≠0) (unit : m=1)
    (q : (b+r)*x^2= -μ*m^2) (cross : (b+r)*x*y= -μ*m*n)
    (mixed : ((b+r)*z+r*a)*x= -μ*m*h) :
    x≠0 ∧ y=x*n ∧ z=x*h-a*(r/(b+r)) ∧
      b= -μ*(1-r/(b+r))/x^2 ∧ r= -μ*(r/(b+r))/x^2 := by
  subst m
  simp only [one_pow,mul_one] at q cross mixed
  have nx : x≠0 := fun h ↦ nm (by simpa [h] using q.symm)
  refine ⟨nx,?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero σ nx)
    linear_combination cross-n*q
  · field_simp
    apply mul_right_cancel₀ nx
    linear_combination mixed-h*q
  · field_simp;linear_combination b*q
  · field_simp;linear_combination r*q

/-- On a specified nonzero normalized binary direction the complete rational
fibre is parametrized by s ≠ 0 and t different from 0 and 1. -/
theorem fiveTernary_axis_fibre (H : NormalForms k 3 5) (model : ∀ x,H.mapValue x=ternarySquareCentreMap x)
    (U : Vec k 3) (unit : U 0=1 ∨ U 1=1) (a μ : k) (nm : μ≠0) (z : Vec k (3+2)) :
    z∈twoEndpointFiber H (squareAxis a) (μ • ternarySquareCentreMap U) ↔
      ∃ s t,squareAxisOpen s t ∧ z=squareAxisLift U a μ s t := by
  refine ⟨?_,fun ⟨s,t,op,eq⟩ ↦ eq ▸ squareAxisLift_valid H model U unit a μ nm s t op⟩
  intro hz
  let x : Vec k 3 := front z
  let b : k := back z 0
  let r : k := back z 1
  have parts : Fin.append x ![b,r]=z := axisParts z
  obtain ⟨non,_,eq⟩ := (axis_eq H model _ _ x b r).mp (parts.symm ▸ hz)
  obtain ⟨br,nsu⟩ := mul_ne_zero_iff.mp non
  obtain ⟨nb,nr⟩ := mul_ne_zero_iff.mp br
  let t := r/(b+r)
  have nt : t≠0 := div_ne_zero nr nsu
  have no : t≠1 := fun e ↦ nb (by have h := (div_eq_one_iff_eq nsu).mp e;linear_combination -h)
  have q (i : Fin 5) := congrFun eq i
  rcases unit with first|second
  · obtain ⟨ns,other,vertical,lft,rgt⟩ := axisScale (x 0) (x 1) (x 2) (U 0) (U 1) (U 2) a b r μ nm nsu first
      (by have h := q 0; simp [ternarySquareCentreMap,squareAxis] at h; linear_combination h)
      (by have h := q 1; simp [ternarySquareCentreMap,squareAxis] at h; linear_combination h) (by have h := q 3; simp [ternarySquareCentreMap,squareAxis] at h; linear_combination h)
    refine ⟨x 0,t,⟨ns,nt,no⟩,parts.symm.trans (congrArg₂ Fin.append ?_ ?_)⟩
    · funext i;fin_cases i
      · simp [squareAxisPoint,first]
      · exact other
      · exact vertical
    · exact congrArg₂ (fun (b₀ r₀ : k) ↦ ![b₀,r₀]) lft rgt
  · obtain ⟨ns,other,vertical,lft,rgt⟩ := axisScale (x 1) (x 0) (x 2) (U 1) (U 0) (U 2) a b r μ nm nsu second
      (by have h := q 2; simp [ternarySquareCentreMap,squareAxis] at h; linear_combination h) (by have h := q 1; simp [ternarySquareCentreMap,squareAxis] at h; linear_combination h) (by have h := q 4; simp [ternarySquareCentreMap,squareAxis] at h; linear_combination h)
    refine ⟨x 1,t,⟨ns,nt,no⟩,parts.symm.trans (congrArg₂ Fin.append ?_ ?_)⟩
    · funext i;fin_cases i
      · exact other
      · simp [squareAxisPoint,second]
      · exact vertical
    · exact congrArg₂ (fun (b₀ r₀ : k) ↦ ![b₀,r₀]) lft rgt

private theorem axisLift_inj (U : Vec k 3) (unit : U 0=1 ∨ U 1=1) (a μ : k) (nm : μ≠0)
    {s t s' t' : k} (ns : s≠0) (eq : squareAxisLift U a μ s t=squareAxisLift U a μ s' t') : s=s' ∧ t=t' := by
  have first (i : Fin 3) : squareAxisPoint U a s t i=squareAxisPoint U a s' t' i := by
    simpa only [squareAxisLift,Fin.append_left] using congrFun eq (i.castAdd 2)
  have ss : s=s' := unit.elim (fun h ↦ by simpa [squareAxisPoint,h] using first 0) (fun h ↦ by simpa [squareAxisPoint,h] using first 1)
  subst s'
  have right : -μ*t/s^2= -μ*t'/s^2 := by simpa only [squareAxisLift,Fin.append_right,Matrix.cons_val_one,Matrix.cons_val_fin_one] using congrFun eq ((1:Fin 2).natAdd 3)
  exact ⟨rfl,mul_left_cancel₀ (neg_ne_zero.mpr nm) ((div_left_inj₀ (pow_ne_zero 2 ns)).mp right)⟩

/-- Arbitrary weights can be summed on this rational chart, without
multiplicity and with all three scalar exclusions. -/
theorem fiveTernary_axis_reindex [Fintype k] (H : NormalForms k 3 5) (model : ∀ x,H.mapValue x=ternarySquareCentreMap x)
    (U : Vec k 3) (unit : U 0=1 ∨ U 1=1) (a μ : k) (nm : μ≠0) (g : Vec k (3+2) → ℂ) :
    (∑ z : Vec k (3+2), if z∈twoEndpointFiber H (squareAxis a) (μ • ternarySquareCentreMap U) then g z else 0)=
      ∑ s : k,∑ t : k,if squareAxisOpen s t then g (squareAxisLift U a μ s t) else 0 := by
  classical
  rw [←Fintype.sum_prod_type (f:= fun v : k×k ↦ if squareAxisOpen v.1 v.2 then g (squareAxisLift U a μ v.1 v.2) else 0),←Finset.sum_filter,←Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun v _ ↦ squareAxisLift U a μ v.1 v.2)
  · exact fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,squareAxisLift_valid H model U unit a μ nm _ _ (Finset.mem_filter.mp hv).2⟩
  · intro v hv w _ eq
    obtain ⟨ss,tt⟩ := axisLift_inj U unit a μ nm (Finset.mem_filter.mp hv).2.1 eq
    exact Prod.ext ss tt
  · intro z hz
    obtain ⟨s,t,op,eq⟩ := (fiveTernary_axis_fibre H model U unit a μ nm z).mp (Finset.mem_filter.mp hz).2
    exact ⟨(s,t),Finset.mem_filter.mpr ⟨Finset.mem_univ _,op⟩,eq.symm⟩
  · exact fun _ _ ↦ rfl

/-- Every nonempty rational fibre occurs on one of the two normalized
binary charts. In particular the zero output has empty fibre. -/
theorem fiveTernary_axis_output (H : NormalForms k 3 5) (model : ∀ x,H.mapValue x=ternarySquareCentreMap x)
    (a : k) (v : Vec k 5) (nz : (twoEndpointFiber H (squareAxis a) v).Nonempty) :
    ∃ (U : Vec k 3) (μ : k), (U 0=1 ∨ U 1=1) ∧ μ≠0 ∧ v=μ • ternarySquareCentreMap U := by
  obtain ⟨z,hz⟩ := nz
  let x : Vec k 3 := front z
  let b : k := back z 0
  let r : k := back z 1
  have parts : Fin.append x ![b,r]=z := axisParts z
  obtain ⟨br,non,eq⟩ := (axis_eq H model _ _ x b r).mp (parts.symm ▸ hz)
  have nsu := (mul_ne_zero_iff.mp br).2
  obtain ⟨s,ns,pivot⟩ : ∃ s : k,s≠0 ∧ (x 0=s ∨ x 1=s) := non.elim (fun n ↦ ⟨_,n,Or.inl rfl⟩) (fun n ↦ ⟨_,n,Or.inr rfl⟩)
  let U : Vec k 3 := ![x 0/s,x 1/s,(x 2+a*r/(b+r))/s]
  refine ⟨U,-(b+r)*s^2,pivot.elim (fun h ↦ Or.inl (by simp [U,h,ns])) (fun h ↦ Or.inr (by simp [U,h,ns])),
    mul_ne_zero (neg_ne_zero.mpr nsu) (pow_ne_zero 2 ns),?_⟩
  funext i
  have h := congrFun eq i
  fin_cases i <;> simp [ternarySquareCentreMap,squareAxis,U] at h ⊢ <;> field_simp <;> first | linear_combination h | linear_combination (b+r)*h

end DimensionGrowth
