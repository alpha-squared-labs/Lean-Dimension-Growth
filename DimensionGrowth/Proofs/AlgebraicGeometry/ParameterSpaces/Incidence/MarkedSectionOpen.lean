/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SpanningSectionOpen
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannProjectionPencil
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionStrata
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedSpecialBoundary

/-! Distinct marked points on a Grassmann section form a constructible
condition. A common nonzero pivot distinguishes affine points on
different projective rays. -/

public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n m s : ℕ}

private abbrev hasCharts (S : Set (Vec k n)) := ∃ b, complexity S b

private theorem inter_hasCharts {A B : Set (Vec k m)} (h : hasCharts A) (g : hasCharts B) : hasCharts (A∩B) := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := g
  exact ⟨_,a.inter b⟩

private theorem finite_all_hasCharts {ι : Type} [Fintype ι] (P : ι → Vec k m → Prop)
    (good : ∀ i, hasCharts {z | P i z}) : hasCharts {z | ∀ i, P i z} := by
  classical
  have all (l : Finset ι) : hasCharts {z | ∀ i∈l, P i z} := by
    induction l using Finset.induction_on with
    | empty =>
      let U : Chart k m := ⟨[],[]⟩
      obtain ⟨b,h⟩ := U.exists_bound
      exact ⟨_,by simpa [Chart.carrier,U] using Chart.complexity_carrier h⟩
    | insert i l _ h =>
      have both := inter_hasCharts (good i) h
      convert both using 1
      ext z
      simp
  simpa using all Finset.univ

private theorem zeros_hasCharts (P : Set (Poly k m)) : hasCharts {z | ∀ f∈P, eval z f=0} := by
  simpa only [zeroLocus_span,aeval_eq_eval] using zeroLocus_complexity (Ideal.span P)

private theorem nonzero_hasCharts (g : Poly k m) : hasCharts {z | eval z g≠0} := by
  let U : Chart k m := ⟨[],[g]⟩
  obtain ⟨b,h⟩ := U.exists_bound
  exact ⟨_,by simpa [Chart.carrier,U] using Chart.complexity_carrier h⟩

private theorem different_hasCharts [IsAlgClosed k] (u v : Fin n → Poly k m) :
    hasCharts {z | (fun j ↦ eval z (u j))≠(fun j ↦ eval z (v j))} := by
  obtain ⟨b,h⟩ := zeros_hasCharts (Set.range fun j ↦ u j-v j)
  obtain ⟨a,complement⟩ := constructibleComplement_bound m b
  refine ⟨a,?_⟩
  convert complement k _ h using 1
  ext z
  simp [funext_iff,sub_eq_zero]

/-- Existence of five distinct chart points on the closed set, in a
specified principal open of that set and on a single nonzero pivot
level. No degree bound for equations of the closed set is needed. -/
theorem fivePointFrame_constructible [IsAlgClosed k] (I : Ideal (Poly k n)) (g : Poly k n)
    (e : Fin 4 ⊕ Fin s ≃ Fin n) :
    ∃ b, complexity {W : Vec k (4*s) | ∃ x : Fin 5 ↪ Vec k n, x 0 (e (.inl 0))≠0 ∧
      ∀ a, x a∈zeroLocus k I ∧ eval (x a) g≠0 ∧ x a∈chartSection e W ∧
        x a (e (.inl 0))=x 0 (e (.inl 0))} b := by
  classical
  let h := e (.inl 0)
  let q := 4*s+5*n
  let u (i : Fin 5) (j : Fin n) : Poly k q := X ((finProdFinEquiv (i,j)).natAdd (4*s))
  let w (j : Fin (4*s)) : Poly k q := X (j.castAdd (5*n))
  let x (z : Vec k q) (i : Fin 5) (j : Fin n) := eval z (u i j)
  let pars (z : Vec k q) (j : Fin (4*s)) := eval z (w j)
  let E (i : Fin 5) : Set (Poly k q) :=
    (aeval (R:=k) (u i)) '' (I : Set (Poly k n)) ∪ Set.range (fun j : Fin s ↦
      (∑ l : Fin 4, u i (e (.inl l))*w (finProdFinEquiv (l,j))) - u i (e (.inr j))) ∪
      {u i h-u 0 h}
  have ev (z : Vec k q) (i : Fin 5) (f : Poly k n) :
      eval z (aeval (u i) f)=eval (x z i) f := by
    change aeval (R:=k) z (aeval (u i) f)=_
    rw [comp_aeval_apply,aeval_eq_eval]; rfl
  let Z (i : Fin 5) (z : Vec k q) := x z i∈zeroLocus k I ∧ x z i∈chartSection e (pars z) ∧ x z i h=x z 0 h
  have closed (i : Fin 5) : hasCharts {z | Z i z} := by
    convert zeros_hasCharts (E i) using 1
    ext z
    change (_ ∧ _ ∧ _) ↔ ∀ f∈E i, eval z f=0
    simp only [E,Set.forall_mem_union,Set.forall_mem_image,SetLike.mem_coe,Set.forall_mem_range,
      Set.forall_mem_singleton,ev,map_sub,map_sum,map_mul,sub_eq_zero,and_assoc]
    rfl
  let good (i : Fin 5) (z : Vec k q) := Z i z ∧ eval (x z i) g≠0
  have each (i : Fin 5) : hasCharts {z | good i z} :=
    inter_hasCharts (closed i) (by simpa only [ev] using nonzero_hasCharts (aeval (u i) g))
  let pairs := {ab : Fin 5 × Fin 5 // ab.1≠ab.2}
  have sep := finite_all_hasCharts (ι:=pairs) (fun a z ↦ x z a.val.1≠x z a.val.2)
    (fun a ↦ different_hasCharts (u a.val.1) (u a.val.2))
  have total := inter_hasCharts (inter_hasCharts (finite_all_hasCharts good each) (nonzero_hasCharts (u 0 h))) sep
  obtain ⟨b,chart⟩ := total
  obtain ⟨a,project⟩ := nonemptyFibre_complexity (4*s) (5*n) b
  have out := project k _ chart
  refine ⟨a,?_⟩
  convert out using 1
  ext W
  have xv (v : Vec k (5*n)) (i : Fin 5) (j : Fin n) : x (Fin.append W v) i j=v (finProdFinEquiv (i,j)) := by
    simp [x,u]
  have param (v : Vec k (5*n)) : pars (Fin.append W v)=W := by ext; simp [pars,w]
  constructor
  · rintro ⟨y,head,on⟩
    let v (l : Fin (5*n)) := y (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
    have same : x (Fin.append W v)=y := by
      funext i j
      rw [xv]
      simp only [v,Equiv.symm_apply_apply]
    refine ⟨v,⟨fun i ↦ ?_,?_⟩,fun a ↦ ?_⟩
    · change (x _ i∈zeroLocus k I ∧ x _ i∈chartSection e (pars _) ∧ x _ i h=x _ 0 h) ∧ _
      rw [same,param]
      exact ⟨⟨(on i).1,(on i).2.2⟩,(on i).2.1⟩
    · change x _ 0 h≠0
      rwa [same]
    · rw [same]
      exact y.injective.ne a.property
  · rintro ⟨v,⟨all,head⟩,sep⟩
    let y := x (Fin.append W v)
    have inj : Function.Injective y := fun i j eq ↦ by
      by_contra ne
      exact sep ⟨(i,j),ne⟩ eq
    refine ⟨⟨y,inj⟩,head,fun i ↦ ?_⟩
    obtain ⟨⟨on,graph,same⟩,nonzero⟩ := all i
    exact ⟨on,nonzero,param v ▸ graph,same⟩

end DimensionGrowth
