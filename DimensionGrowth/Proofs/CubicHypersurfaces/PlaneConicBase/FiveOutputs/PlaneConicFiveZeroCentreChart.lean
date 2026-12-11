/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveNonoppositeCentre
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! The exceptional centre on the two original endpoint opens.
The four mixed frequency components determine the scalar and three
conditions before the remaining ternary quadric is considered. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The remaining points are described by the original two scalars
and a ternary vector on the centre quadric, in any marked rank. -/
theorem planeConicFive_nonoppositeZeroCentre {k : Type} [Field k] {n : ℕ} (E : Endpoint k n 5 4)
    (A : Mat (Alg k) 3) (out : ∀ x,(fun i ↦ eval x (E.H i))=planeConicFiveValues A x)
    (marked : ∀ x∈E.normalOpen,x 0≠0) (h l : Vec k n) (z : Vec (Alg k) (4+2))
    (mem : z∈(E.reduced h l true).domain 0) (exceptional : z∉planeConicFiveRegularCentre E h l) :
    let p := (E.frame (extendVec (algebraMap k (Alg k)) h)).2
    let v := normalCovector E.frame (extendVec (algebraMap k (Alg k)) l)
    let U := -(v 1)/(p 0)^2
    let α := -(v 0+U*quad A (Fin.tail p))/U
    p 0≠0 ∧ U≠0 ∧ (∀ j : Fin 4,v j.succ= -U*(p 0*p j)) ∧
      ∃ (ρ : Alg k) (Z : Vec (Alg k) 3), ρ≠0 ∧ 1-ρ≠0 ∧
        z=Fin.append (Fin.cons 0 Z-ρ • p) ![U/ρ,U/(1-ρ)] ∧ quad A Z=α*ρ*(1-ρ) := by
  intro p v U α
  let x : Vec (Alg k) 4 := front z
  let b := back z 0
  let r := back z 1
  let σ := b+r
  let ρ := r/σ
  let u := b*r/σ
  let y := x+ρ • p
  have zero : (σ • x+r • p) 0=0 := Classical.byContradiction fun live ↦ exceptional ⟨mem,live⟩
  obtain ⟨sc,left,_,eq⟩ := (pairedEndpoint_reduced_mem E h l z).mp mem
  have nb : b≠0 := sc.1
  have nr : r≠0 := sc.2.1
  have ns : σ≠0 := sc.2.2
  have nρ : ρ≠0 := div_ne_zero nr ns
  have nu : u≠0 := div_ne_zero (mul_ne_zero nb nr) ns
  have one : 1-ρ=b/σ := by dsimp only [ρ];field_simp [ns];dsimp only [σ];ring
  have n1 : 1-ρ≠0 := one ▸ div_ne_zero nb ns
  have sr : σ*ρ=r := by dsimp [ρ];field_simp
  have sb : σ*(1-ρ)=b := by rw [one];field_simp
  have su : σ*ρ*(1-ρ)=u := by rw [sr,one];dsimp [u];ring
  have cent : y 0=0 := by
    apply (mul_eq_zero.mp (show σ*y 0=0 from ?_)).resolve_left ns
    change σ*(x 0+ρ*p 0)=0
    rw [mul_add,←mul_assoc,sr];exact zero
  have px : p 0≠0 := fun hp ↦ marked x left (by simpa [y,hp] using cent)
  have rel (i : Fin 5) : σ*planeConicFiveValues A y i+u*planeConicFiveValues A p i= -v i := by
    rw [←out,←out]
    change σ*eval (x+ρ • p) (E.H i)+u*eval p (E.H i)= -v i
    rw [quadratic_endpoint_interpolation (E.quad i)]
    have e : b*eval x (E.H i)+r*eval (x+p) (E.H i)+v i=0 := congrFun eq i
    linear_combination e+(eval x (E.H i))*sb+(eval (x+p) (E.H i))*sr-(eval p (E.H i))*su
  have vf (j : Fin 4) : v j.succ= -u*(p 0*p j) := by
    have e := rel j.succ
    change σ*(y 0*y j)+u*(p 0*p j)= -v j.succ at e
    rw [cent,zero_mul,mul_zero,zero_add] at e
    linear_combination e
  have fixed : U=u := by
    change -(v (0:Fin 4).succ)/(p 0)^2=u
    rw [vf];field_simp
  have orig : Fin.cons 0 (Fin.tail y)=y := by rw [←cent];exact Fin.cons_self_tail y
  have first : u/ρ=b := by dsimp [u,ρ];field_simp
  have second : u/(1-ρ)=r := by rw [one];dsimp [u];field_simp
  refine ⟨px,fixed ▸ nu,fixed ▸ vf,ρ,Fin.tail y,nρ,n1,?_,?_⟩
  · rw [orig,fixed,first,second,show y-ρ • p=x from add_sub_cancel_right ..]
    have read : (![b,r] : Vec (Alg k) 2)=back z := funext fun i ↦ by fin_cases i <;> rfl
    rw [read];exact Fin.append_castAdd_natAdd.symm
  · have e := rel 0
    change σ*quad A (Fin.tail y)+u*quad A (Fin.tail p)= -v 0 at e
    change quad A (Fin.tail y)=(-(v 0+U*quad A (Fin.tail p))/U)*ρ*(1-ρ)
    rw [fixed]
    field_simp
    linear_combination (ρ*(1-ρ))*e-(quad A (Fin.tail y))*(su)

end DimensionGrowth
