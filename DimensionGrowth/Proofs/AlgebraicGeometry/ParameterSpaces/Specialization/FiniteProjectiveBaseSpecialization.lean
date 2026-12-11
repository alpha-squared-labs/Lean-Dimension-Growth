/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.GenericFiniteOutputSpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreReductionTests

/-! Specialization of a finite projective base uses its t fixed affine
charts. Their normalized vectors are actual points of the affine schemes
cut out by the original equations and one coordinate equal to one. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

private def baseChart {k : Type} [Field k] {f t : ℕ} (M : NormalForms k t f) (i : Fin t) :
    Set (Vec k t) := {x | M.mapValue x=0 ∧ x i=1}

private theorem baseChart_finite_iff {k : Type} [Field k] {f t : ℕ} (M : NormalForms k t f) :
    M.base.Finite ↔ ∀ i, (baseChart M i).Finite := by
  have root (x : Vec k t) (h : M.mapValue x=0) (a : k) : M.mapValue (a • x)=0 := by
    funext j
    change eval (a • x) (M.outputs j)=0
    rw [(M.quadratic j).eval_smul,show eval x (M.outputs j)=0 from congrFun h j,mul_zero]
  have nz (i : Fin t) (x : Vec k t) (h : x∈baseChart M i) : x≠0 := by
    intro zero
    exact zero_ne_one ((congrFun zero i).symm.trans h.2)
  constructor
  · intro finite i
    let norm (p : Point k t) := (p.rep i)⁻¹ • p.rep
    apply (finite.image norm).subset
    intro x hx
    let p := Projectivization.mk k x (nz i x hx)
    obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep k x (nz i x hx)
    have rep : (a:k) • x=p.rep := ha
    have on : p∈M.base := (congrArg (fun y ↦ M.mapValue y=0) rep).mp (root x hx.1 a)
    have coord : p.rep i=(a:k) := (congrFun rep i).symm.trans (by
      change (a:k)*x i=(a:k)
      rw [hx.2,mul_one])
    refine ⟨p,on,?_⟩
    change (p.rep i)⁻¹ • p.rep=x
    rw [coord,←rep,inv_smul_smul₀ a.ne_zero]
  · intro finite
    let pack (i : Fin t) (x : baseChart M i) := Projectivization.mk k x.val (nz i x.val x.property)
    have small (i : Fin t) : (Set.range (pack i)).Finite := by
      let _ := (finite i).to_subtype
      exact Set.finite_range _
    apply (Set.finite_iUnion small).subset
    intro p hp
    obtain ⟨i,hi⟩ := Function.ne_iff.mp p.rep_ne_zero
    have h : p.rep i≠0 := hi
    let x := (p.rep i)⁻¹ • p.rep
    have on : x∈baseChart M i := ⟨root _ hp _,by change (p.rep i)⁻¹*p.rep i=1; rw [inv_mul_cancel₀ h]⟩
    refine Set.mem_iUnion.mpr ⟨i,⟨x,on⟩,?_⟩
    exact ((Projectivization.mk_eq_mk_iff' k _ _ _ _).mpr ⟨(p.rep i)⁻¹,rfl⟩).trans p.mk_rep

/-- All residue maps preserving a fixed finite coefficient pattern
preserve finiteness of the projective base, including the empty case. -/
theorem finiteProjectiveBase_reductionTests {R : Type} [CommRing R] {f t : ℕ}
    (Q : Fin f → Poly R t) :
    ∃ S : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ c∈S, φ c=0 ↔ ψ c=0) →
      ∀ (M : NormalForms k t f) (N : NormalForms l t f),
        (∀ i,M.outputs i=map φ (Q i)) → (∀ i,N.outputs i=map ψ (Q i)) →
        M.base.Finite → N.base.Finite := by
  let equations (i : Fin t) : Fin (f+1) → Poly R t := Fin.cons (X i-1) Q
  choose S test using fun i ↦ finiteFibre_reductionTests (equations i)
  refine ⟨Finset.univ.biUnion S,?_⟩
  intro k l _ _ _ _ φ ψ same M N oldQ newQ base
  have carrier {E : Type} [Field E] (ρ : R →+* E) (O : NormalForms E t f)
      (q : ∀ i,O.outputs i=map ρ (Q i)) (i : Fin t) :
      {x : Vec E t | ∀ j,eval₂ ρ x (equations i j)=0}=baseChart O i := by
    ext x
    change (∀ j,eval₂ ρ x (equations i j)=0) ↔ O.mapValue x=0 ∧ x i=1
    rw [Fin.forall_fin_succ]
    have value (j) : eval₂ ρ x (Q j)=O.mapValue x j := by
      change eval₂ ρ x (Q j)=eval x (O.outputs j)
      rw [q,eval_map]
    have first : eval₂ ρ x (X i-1 : Poly R t)=x i-1 := by
      change eval₂Hom ρ x (X i-1)=_
      simp
    simp only [equations,Fin.cons_zero,Fin.cons_succ,first,sub_eq_zero,value,_root_.funext_iff,Pi.zero_apply,and_comm]
  apply (baseChart_finite_iff N).mpr
  intro i
  rw [←carrier ψ N newQ i]
  apply test i k l φ ψ (fun c hc ↦ same c (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hc⟩))
  rw [carrier φ M oldQ i]
  exact (baseChart_finite_iff M).mp base i

end DimensionGrowth
