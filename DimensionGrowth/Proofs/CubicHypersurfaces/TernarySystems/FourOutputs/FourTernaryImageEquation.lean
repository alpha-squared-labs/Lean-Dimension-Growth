/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.Algebra.MvPolynomial.Units
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Elimination for the rational map to projective three-space defined
by four independent ternary quadrics. The coefficients of the implicit
equation lie in the original field. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem relation_of_dimension {k : Type} [Field k] {m n d : ℕ} (Q : Fin n → Poly k m)
    (quadratic : ∀ i,(Q i).IsHomogeneous 2)
    (more : ¬ (n+d-1).choose d ≤ (m+2*d-1).choose (2*d)) :
    ∃ P : Poly k n, P≠0 ∧ P.IsHomogeneous d ∧ aeval Q P=0 := by
  let U := homogeneousSubmodule (Fin n) k d
  let V := homogeneousSubmodule (Fin m) k (2*d)
  let f := (aeval (R:=k) Q).toLinearMap
  let g := (f.domRestrict U).codRestrict V (fun p ↦ IsHomogeneous.aeval p.property Q quadratic)
  have neg : ¬ Function.Injective g := by
    intro inj
    have bound := LinearMap.finrank_le_finrank_of_injective (f:=g) inj
    change finrank k U≤finrank k V at bound
    simp only [U,V,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,Fintype.card_fin,Nat.multichoose_eq] at bound
    exact more bound
  have nonzero : g.ker≠⊥ := fun eq ↦ neg (LinearMap.ker_eq_bot.mp eq)
  obtain ⟨p,hp,np⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonzero
  exact ⟨p.val,fun h ↦ np (Subtype.ext h),p.property,congrArg Subtype.val (LinearMap.mem_ker.mp hp)⟩

private theorem degreeOne_relation_eq_zero {k : Type} [Field k] {m n : ℕ} {Q : Fin n → Poly k m}
    (indep : LinearIndependent k Q) {P : Poly k n} (lin : P.IsHomogeneous 1)
    (relation : aeval Q P=0) : P=0 := by
  obtain ⟨v,rfl⟩ := homogeneous_one lin
  have vanish : Fintype.linearCombination k Q v=0 := by
    simpa only [linForm,map_sum,map_mul,aeval_C,MvPolynomial.algebraMap_eq,aeval_X,Fintype.linearCombination_apply,smul_eq_C_mul] using relation
  have zv : v=0 := funext (Fintype.linearIndependent_iff.mp indep v vanish)
  simp [zv,linForm]

private theorem homogeneous_relation_of_relation {k : Type} [Field k] {m n : ℕ} (Q : Fin n → Poly k m)
    (quadratic : ∀ i,(Q i).IsHomogeneous 2) (p : Poly k n) (nz : p≠0) (rel : aeval Q p=0) :
    ∃ (j : ℕ) (P : Poly k n), j≤p.totalDegree ∧ P≠0 ∧ P.IsHomogeneous j ∧ aeval Q P=0 := by
  classical
  obtain ⟨a,ha⟩ := support_nonempty.mpr nz
  let d := a.degree
  have le : d≤p.totalDegree := le_totalDegree ha
  refine ⟨d,homogeneousComponent d p,le,?_,homogeneousComponent_mem d p,?_⟩
  · exact support_nonempty.mp ⟨a,by rw [support_homogeneousComponent]; exact Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  have sum := congrArg (fun h : Poly k n ↦ homogeneousComponent (2*d) (aeval Q h)) (sum_homogeneousComponent p)
  simp only [map_sum,rel,map_zero] at sum
  rw [Finset.sum_eq_single d] at sum
  · simpa only [homogeneousComponent_eq_self ((homogeneousComponent_mem d p).aeval Q quadratic)] using sum
  · intro j _ unequal
    rw [homogeneousComponent_of_mem ((homogeneousComponent_mem j p).aeval Q quadratic),ite_eq_right (by omega)]
  · intro miss
    exact (miss (Finset.mem_range.mpr (Nat.lt_succ_of_le le))).elim

/-- A minimal homogeneous relation of the quadratic map is irreducible.
The upper degree is supplied by the dimensions of the graded pieces. -/
private theorem equation_of_dimension {k : Type} [Field k] {m n D : ℕ} (Q : Fin n → Poly k m)
    (quadratic : ∀ i,(Q i).IsHomogeneous 2) (indep : LinearIndependent k Q)
    (more : ¬ (n+D-1).choose D ≤ (m+2*D-1).choose (2*D)) :
    ∃ (d : ℕ) (P : Poly k n), 2≤d ∧ d≤D ∧ P.IsHomogeneous d ∧ Irreducible P ∧
      aeval Q P=0 ∧ ∀ x : Vec k m,eval (fun i ↦ eval x (Q i)) P=0 := by
  classical
  let R (d : ℕ) := ∃ P : Poly k n, P≠0 ∧ P.IsHomogeneous d ∧ aeval Q P=0
  have atUpper : R D := relation_of_dimension Q quadratic more
  have existsD : ∃ d,R d := ⟨D,atUpper⟩
  let d := Nat.find existsD
  have atD : R d := Nat.find_spec existsD
  obtain ⟨P,np,hp,rel⟩ := atD
  have upper : d≤D := Nat.find_min' existsD atUpper
  have mind (j : ℕ) (r : R j) : d≤j := Nat.find_min' existsD r
  have degree := hp.totalDegree np
  have lower : 2≤d := by
    by_contra! small
    interval_cases d
    · have const := totalDegree_eq_zero_iff_eq_C.mp degree
      rw [const,aeval_C] at rel
      rw [MvPolynomial.algebraMap_eq,C_eq_zero] at rel
      exact np (const.trans (by simp [rel]))
    · exact np (degreeOne_relation_eq_zero indep hp rel)
  have irr : Irreducible P := by
    refine ⟨fun u ↦ ?_,?_⟩
    · have z := (isUnit_iff_totalDegree_eq_zero np).mp u
      omega
    intro a b fac
    by_contra! units
    have prod : a*b≠0 := fac ▸ np
    have na := left_ne_zero_of_mul prod
    have nb := right_ne_zero_of_mul prod
    have da : a.totalDegree≠0 := fun z ↦ units.1 ((isUnit_iff_totalDegree_eq_zero na).mpr z)
    have db : b.totalDegree≠0 := fun z ↦ units.2 ((isUnit_iff_totalDegree_eq_zero nb).mpr z)
    have sum := totalDegree_mul_of_isDomain na nb
    rw [← fac,degree] at sum
    rw [fac] at hp rel
    rw [map_mul] at rel
    rcases mul_eq_zero.mp rel with zero | zero
    · obtain ⟨j,P,le,nz,hom,van⟩ := homogeneous_relation_of_relation Q quadratic a na zero
      have bound := mind j ⟨P,nz,hom,van⟩
      omega
    · obtain ⟨j,P,le,nz,hom,van⟩ := homogeneous_relation_of_relation Q quadratic b nb zero
      have bound := mind j ⟨P,nz,hom,van⟩
      omega
  refine ⟨d,P,lower,upper,hp,irr,rel,?_⟩
  intro x
  have van := congrArg (aeval (R:=k) x) rel
  rw [comp_aeval_apply,map_zero] at van
  exact van

/-- An irreducible homogeneous equation, of degree between two and eight,
containing the projective image. Its polynomial identity also holds at
the base points of the rational map. -/
theorem fourTernary_outputEquation {k : Type} [Field k] (Q : Fin 4 → Poly k 3)
    (quadratic : ∀ i,(Q i).IsHomogeneous 2) (indep : LinearIndependent k Q) :
    ∃ (d : ℕ) (P : Poly k 4), 2≤d ∧ d≤8 ∧ P.IsHomogeneous d ∧ Irreducible P ∧
      aeval Q P=0 ∧ ∀ x : Vec k 3,eval (fun i ↦ eval x (Q i)) P=0 :=
  equation_of_dimension Q quadratic indep (by decide)

/-- The three independent binary quadrics satisfy a homogeneous irreducible
conic equation over the given field. -/
theorem threeBinary_outputConic {k : Type} [Field k] (Q : Fin 3 → Poly k 2)
    (quadratic : ∀ i,(Q i).IsHomogeneous 2) (indep : LinearIndependent k Q) :
    ∃ P : Poly k 3, P.IsHomogeneous 2 ∧ Irreducible P ∧ aeval Q P=0 ∧
      ∀ x : Vec k 2,eval (fun i ↦ eval x (Q i)) P=0 := by
  obtain ⟨d,P,lo,hi,hom,irr,rel,ev⟩ := equation_of_dimension (D:=2) Q quadratic indep (by decide)
  exact ⟨P,(le_antisymm hi lo) ▸ hom,irr,rel,ev⟩

end DimensionGrowth
