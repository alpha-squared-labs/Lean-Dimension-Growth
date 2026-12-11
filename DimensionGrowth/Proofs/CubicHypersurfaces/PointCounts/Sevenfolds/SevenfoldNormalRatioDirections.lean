/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalPlaneRatios
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-! A fixed direction annihilating all output ratios of a primitive
homogeneous system annihilates its actual polynomials. Consequently the
projective fibre lines of an essential system cannot all pass through
a fixed finite set on a dense open. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n f d : ℕ}

/-- Removing the denominator of a common logarithmic derivative by
unique factorization, and then comparing degrees, proves polar vanishing
without extending the coefficient field. -/
theorem primitiveForms_ratioDirection (Q : Fin f → Poly k n) (hom : ∀ i,(Q i).IsHomogeneous (d+1))
    (primitive : ∀ A,(∀ i,A∣Q i) → IsUnit A) (j : Fin f) (nj : Q j≠0) (p : Vec k n) :
    (∀ i,Q j*polar (Q i) p=polar (Q j) p*Q i) ↔ ∀ i,p∈vertex (Q i) := by
  refine ⟨fun ratio ↦ ?_,fun v i ↦ by rw [show polar (Q i) p=0 from v i,show polar (Q j) p=0 from v j]; simp⟩
  let _ := UniqueFactorizationMonoid.toGCDMonoid (Poly k n)
  let g := gcd (Q j) (polar (Q j) p)
  obtain ⟨den,num,eqDen,eqNum,unit⟩ := extract_gcd (Q j) (polar (Q j) p)
  change Q j=g*den at eqDen
  change polar (Q j) p=g*num at eqNum
  have ng : g≠0 := left_ne_zero_of_mul (eqDen ▸ nj)
  have e (i) : den*polar (Q i) p=num*Q i := mul_left_cancel₀ ng (by
    rw [←mul_assoc,←mul_assoc,←eqDen,←eqNum,ratio])
  have cop : IsRelPrime den num := gcd_isUnit_iff_isRelPrime.mp unit
  have ud := primitive den (fun i ↦ cop.dvd_of_dvd_mul_left ⟨polar (Q i) p,(e i).symm⟩)
  obtain ⟨r,hr⟩ := (ud.dvd : den∣num)
  have dvd : Q j∣polar (Q j) p := ⟨r,by rw [eqNum,hr,eqDen,mul_assoc]⟩
  have zero : polar (Q j) p=0 := by
    by_contra nz
    have deg := totalDegree_le_of_dvd_of_isDomain dvd nz
    have der : (polar (Q j) p).IsHomogeneous d := IsHomogeneous.sum _ _ _ (fun i _ ↦ by
      rw [smul_eq_C_mul]; exact (show (pderiv i (Q j)).IsHomogeneous d from (hom j).pderiv).C_mul _)
    rw [(hom j).totalDegree nj,der.totalDegree nz] at deg
    omega
  intro i
  exact (mul_eq_zero.mp ((ratio i).trans (by rw [zero,zero_mul]))).resolve_left nj

private theorem fibreLine_ratioPolar [Infinite k] (g h : Poly k n) (x p : Vec k n)
    (van : ∀ y∈(k ∙ x)⊔(k ∙ p), eval y g*eval x h=eval y h*eval x g) :
    eval x h*eval x (polar g p)=eval x (polar h p)*eval x g := by
  let U := (k ∙ x)⊔(k ∙ p)
  let T := C (eval x h)*g-C (eval x g)*h
  have ident : polar T p=C (eval x h)*polar g p-C (eval x g)*polar h p := by
    simp only [T,polar,map_sub,pderiv_mul,pderiv_C,zero_mul,zero_add,
      smul_eq_C_mul,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  have vanish (y) (hy : y∈U) : eval y T=0 := by
    simp only [T,map_sub,map_mul,eval_C,sub_eq_zero]
    simpa only [mul_comm] using van y hy
  have hx : x∈U := (show k ∙ x≤U from le_sup_left) (Submodule.mem_span_singleton_self _)
  have hp : p∈U := (show k ∙ p≤U from le_sup_right) (Submodule.mem_span_singleton_self _)
  have out := polar_vanishes_on_subspace vanish hp x hx
  rw [ident,map_sub,map_mul,map_mul,eval_C,eval_C,sub_eq_zero] at out
  exact out.trans (mul_comm ..)

/-- Given finitely many nonzero centres, on a nonempty principal open
none of the lines joining a source point to a centre is contained in
its projective fibre. The open lies in a specified output chart. -/
theorem primitiveForms_avoidFibreCentres [Infinite k] (Q : Fin f → Poly k n)
    (hom : ∀ i,(Q i).IsHomogeneous (d+1)) (primitive : ∀ A,(∀ i,A∣Q i) → IsUnit A)
    (essential : ∀ p,(∀ i,p∈vertex (Q i)) → p=0) (j : Fin f) (nj : Q j≠0)
    (centres : Finset (Vec k n)) (nonzero : ∀ p∈centres,p≠0) :
    ∃ R : Poly k n,R≠0 ∧ ∀ x,eval x R≠0 → eval x (Q j)≠0 ∧ ∀ p∈centres,
      ∃ y∈(k ∙ x)⊔(k ∙ p),∃ i,eval y (Q i)*eval x (Q j)≠eval y (Q j)*eval x (Q i) := by
  classical
  let cross (p : Vec k n) (i) := Q j*polar (Q i) p-polar (Q j) p*Q i
  have witness (p : centres) : ∃ i,cross p i≠0 := by
    by_contra! zero
    exact nonzero p.val p.property (essential _ ((primitiveForms_ratioDirection Q hom primitive j nj p.val).mp
      (fun i ↦ sub_eq_zero.mp (zero i))))
  choose w active using witness
  let R := Q j*∏ p : centres,cross p (w p)
  refine ⟨R,mul_ne_zero nj (Finset.prod_ne_zero_iff.mpr fun p _ ↦ active p),?_⟩
  intro x hx
  simp only [R,map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies] at hx
  refine ⟨hx.1,?_⟩
  intro p hp
  let u : centres := ⟨p,hp⟩
  by_contra! all
  have eq := fibreLine_ratioPolar (Q (w u)) (Q j) x p (fun y hy ↦ all y hy (w u))
  exact hx.2 u (by simpa only [cross,map_sub,map_mul,sub_eq_zero] using eq)

/-- In the linear singular fourfold branch of the cubic sevenfold classification the fixed
finite list of possible fibre centres cannot cover the general source. -/
theorem sevenfold_linearSpan_avoidFibreCentres {K : Type} [Field K] [CharZero K] {F : Poly K 9}
    (geo : geoForm 3 F) (large : 8≤effective F) (image : affineDim (gaussCone (geometric F))≤5)
    (sing : affineDim (singularCone (geometric F))=5) (span : spanCase F 4) :
    ∃ s,∃ M : NormalForms (Alg K) 4 s,M.hasModel (geometric F) ∧ (s=4 ∨ s=5) ∧
      ∀ (j : Fin s) (centres : Finset (Vec (Alg K) 4)),(∀ p∈centres,p≠0) →
        ∃ R : Poly (Alg K) 4,R≠0 ∧ ∀ x,eval x R≠0 → eval x (M.outputs j)≠0 ∧ ∀ p∈centres,
          ∃ y∈((Alg K) ∙ x)⊔((Alg K) ∙ p),∃ i,
            eval y (M.outputs i)*eval x (M.outputs j)≠eval y (M.outputs j)*eval x (M.outputs i) := by
  obtain ⟨s,M,model,outputs,_,_,essential,primitive⟩ := sevenfold_linearSpan_normalBase geo large image sing span
  exact ⟨s,M,model,outputs,fun j centres nz ↦ primitiveForms_avoidFibreCentres M.outputs M.quadratic primitive
    essential j (M.independent.ne_zero j) centres nz⟩

end DimensionGrowth
