/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Models
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreReductionTests
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization
import Mathlib.Algebra.MvPolynomial.Funext

/-! Uniform coefficient tests for a generically finite polynomial output.
The finite-fibre test is first constructed over the whole output space.
Each test that is generically nonzero on the image gives one factor in
the principal open in the new field. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem eval_somewhere_nonzero {k : Type} [Field k] [Infinite k] {n : ℕ}
    {Q : Poly k n} (nonzero : Q≠0) : ∃ x : Vec k n, eval x Q≠0 := by
  by_contra! all
  exact nonzero (MvPolynomial.funext fun x ↦ (all x).trans (map_zero _).symm)

/-- The tests are fixed over the coefficient ring before either field
and preserve a nonempty open of finite fibres on the image. No bounded
degree for the supplied witness to generic finiteness is assumed. -/
theorem genericallyFiniteOutput_reductionTests {R : Type} [CommRing R] {f t : ℕ}
    (Q : Fin f → Poly R t) :
    ∃ S : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ c∈S, φ c=0 ↔ ψ c=0) →
      ∀ (M : NormalForms k t f) (N : NormalForms l t f),
        (∀ i,M.outputs i=map φ (Q i)) → (∀ i,N.outputs i=map ψ (Q i)) →
        M.genericallyFinite → N.genericallyFinite := by
  let equations (i : Fin f) : Poly (Poly R f) t := map C (Q i)-C (X i)
  obtain ⟨U,fibres⟩ := finiteFibre_reductionTests equations
  let P (u : Poly R f) := aeval Q u
  let coeffs (u : Poly R f) := (P u).support.image (P u).coeff
  refine ⟨U.biUnion coeffs,?_⟩
  intro k l _ _ _ _ φ ψ agrees M N oldQ newQ gen
  have identity (v) (vu : v∈U) : map φ (P v)=0 ↔ map ψ (P v)=0 := by
    have h (c) (hc : c∈coeffs v) := agrees c (Finset.mem_biUnion.mpr ⟨v,vu,hc⟩)
    exact ⟨coefficientTests _ _ _ h,coefficientTests _ _ _ (fun c hc ↦ (h c hc).symm)⟩
  let A := U.filter (fun v ↦ map φ (P v)≠0)
  let cut := ∏ v∈A,v
  have oldActive (v) (h : v∈A) : map φ (P v)≠0 := (Finset.mem_filter.mp h).2
  have newActive (v) (h : v∈A) : map ψ (P v)≠0 :=
    (not_congr (identity _ (Finset.mem_filter.mp h).1)).mp (oldActive v h)
  have cutNonzero {E : Type} [Field E] (ρ : R →+* E) (nz : ∀ v∈A,map ρ (P v)≠0) :
      map ρ (P cut)≠0 := by
    simp only [P,cut,map_prod,Finset.prod_ne_zero_iff] at *
    exact nz
  have read {E : Type} [Field E] (ρ : R →+* E) (O : NormalForms E t f)
      (q : ∀ i,O.outputs i=map ρ (Q i)) (x : Vec E t) (v : Poly R f) :
      eval x (map ρ (P v))=eval₂ ρ (O.mapValue x) v := by
    rw [show P v=aeval Q v from rfl,map_aeval_eq_aeval_map_map]
    change aeval (R:=E) x (aeval _ _)=_
    rw [comp_aeval_apply,aeval_eq_eval,eval_map]
    exact congrArg (fun s : Vec E f ↦ eval₂ ρ s v) (funext fun i ↦ by
      change eval x (map ρ (Q i))=eval x (O.outputs i)
      rw [q])
  obtain ⟨g,⟨x₀,good₀⟩,oldFibres⟩ := gen
  let G := aeval M.outputs g
  have gval (x : Vec k t) : eval x G=eval (M.mapValue x) g := by
    change aeval (R:=k) x (aeval M.outputs g)=_
    rw [comp_aeval_apply,aeval_eq_eval]; rfl
  have ng : G≠0 := fun zero ↦ good₀ (by rw [←gval,zero,map_zero])
  obtain ⟨x,good⟩ := eval_somewhere_nonzero (mul_ne_zero ng (cutNonzero φ oldActive))
  rw [map_mul,mul_ne_zero_iff,gval,read φ M oldQ,show cut=∏ v∈A,v from rfl] at good
  have oprod : ∀ v∈A, eval₂ φ (M.mapValue x) v≠0 := by
    simpa only [←coe_eval₂Hom,map_prod,Finset.prod_ne_zero_iff] using good.2
  obtain ⟨w,openW⟩ := eval_somewhere_nonzero (cutNonzero ψ newActive)
  refine ⟨map ψ cut,⟨w,?_⟩,?_⟩
  · rw [eval_map,←read ψ N newQ]
    exact openW
  intro y hy
  by_cases no : (N.fiber y)=∅
  · rw [no]; exact Set.finite_empty
  obtain ⟨z,hz⟩ := Set.ne_empty_iff_nonempty.mp no
  have level : N.mapValue z=y := hz
  have nprod : ∀ v∈A,eval₂ ψ y v≠0 := by
    simpa only [eval_map,cut,←coe_eval₂Hom,map_prod,Finset.prod_ne_zero_iff] using hy
  let α := eval₂Hom φ (M.mapValue x)
  let β := eval₂Hom ψ y
  have pattern (v) (vu : v∈U) : α v=0 ↔ β v=0 := by
    by_cases active : v∈A
    · exact iff_of_false (oprod v active) (nprod v active)
    have van : map φ (P v)=0 := by simpa [A,vu] using active
    have newVan := (identity _ vu).mp van
    refine iff_of_true ?_ ?_
    · change eval₂ φ (M.mapValue x) v=0
      rw [←read φ M oldQ,van,map_zero]
    · change eval₂ ψ y v=0
      rw [←level,←read ψ N newQ,newVan,map_zero]
  have eqFibre {E : Type} [Field E] (ρ : R →+* E) (O : NormalForms E t f)
      (q : ∀ i,O.outputs i=map ρ (Q i)) (u : Vec E f) :
      {a : Vec E t | ∀ j,eval₂ (eval₂Hom ρ u) a (equations j)=0}=O.fiber u := by
    ext a
    change (∀ j, (eval₂Hom (eval₂Hom ρ u) a) (map C (Q j)-C (X j))=0) ↔ O.mapValue a=u
    have value (j : Fin f) : (eval₂Hom (eval₂Hom ρ u) a) (map C (Q j))=O.mapValue a j := by
      change eval₂ (eval₂Hom ρ u) a (map C (Q j))=eval a (O.outputs j)
      rw [eval₂_map,q,eval_map,show (eval₂Hom ρ u).comp C=ρ from RingHom.ext fun _ ↦ eval₂_C ..]
    simp only [map_sub,value,eval₂Hom_C,eval₂Hom_X',sub_eq_zero,_root_.funext_iff]
  rw [←eqFibre ψ N newQ y]
  apply fibres k l α β pattern
  rw [eqFibre φ M oldQ (M.mapValue x)]
  exact oldFibres _ good.1

end DimensionGrowth
