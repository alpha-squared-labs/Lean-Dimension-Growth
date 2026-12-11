/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.InnerProjectionDegreeDrop
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SpanningSectionOpen
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearInverseProjection
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import Mathlib.Algebra.MvPolynomial.Polynomial

/-! Geometric fibres of a projection away from a point. The two conditions
that a fibre is nonempty and that it has two distinct points are
constructible. A nonvertex centre gives finite fibres on a principal open
of the actual image closure. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {n : ℕ}

/-- All chart tests for a constructible set have constant truth values
on a single dense open in an irreducible affine set. -/
theorem constructible_constantOnPrimeOpen (I : Ideal (Poly k n)) (prime : I.IsPrime)
    {V : Set (Vec k n)} (construct : ∃ b, complexity V b) :
    ∃ D : Poly k n, D∉I ∧ ∀ x∈zeroLocus k I, eval x D≠0 →
      ∀ y∈zeroLocus k I, eval y D≠0 → (x∈V ↔ y∈V) := by
  classical
  obtain ⟨_,_,L,_,_,cover⟩ := construct
  let tests := (L.flatMap fun C ↦ C.equations++C.inequations).toFinset
  let active := tests.filter fun f ↦ f∉I
  let D := ∏ f∈active, f
  have nd : D∉I := fun h ↦ by
    obtain ⟨f,mem,van⟩ := (prime.prod_mem_iff_exists_mem active).mp h
    exact (Finset.mem_filter.mp mem).2 van
  refine ⟨D,nd,fun x hx nx y hy ny ↦ ?_⟩
  have zero (z : Vec k n) (hz : z∈zeroLocus k I) (nz : eval z D≠0)
      (f : Poly k n) (hf : f∈tests) : eval z f=0 ↔ f∈I := by
    refine ⟨fun h ↦ ?_,hz f⟩
    by_contra nf
    have member : f∈active := Finset.mem_filter.mpr ⟨hf,nf⟩
    exact nz (by rw [show D=∏ f∈active,f from rfl,map_prod];exact Finset.prod_eq_zero member h)
  have carrier (C : Chart k n) (hc : C∈L) : x∈C.carrier ↔ y∈C.carrier := by
    have same (f : Poly k n) (mem : f∈C.equations++C.inequations) :
        eval x f=0 ↔ eval y f=0 := by
      have t : f∈tests := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨C,hc,mem⟩)
      exact (zero x hx nx f t).trans (zero y hy ny f t).symm
    constructor
    · rintro ⟨eq,ne⟩
      exact ⟨fun f hf ↦ (same f (List.mem_append_left _ hf)).mp (eq f hf),
        fun f hf ↦ (not_congr (same f (List.mem_append_right _ hf))).mp (ne f hf)⟩
    · rintro ⟨eq,ne⟩
      exact ⟨fun f hf ↦ (same f (List.mem_append_left _ hf)).mpr (eq f hf),
        fun f hf ↦ (not_congr (same f (List.mem_append_right _ hf))).mpr (ne f hf)⟩
  rw [cover]
  exact ⟨fun ⟨C,h,hx⟩ ↦ ⟨C,h,(carrier C h).mp hx⟩,fun ⟨C,h,hy⟩ ↦ ⟨C,h,(carrier C h).mpr hy⟩⟩

/-- A missing point of one projected line gives a principal open on which
all line fibres are finite. -/
theorem projectionTail_finiteOpen {S : Set (Vec k (n+1))} (closed : algebraicSet S)
    (nonvertex : ∃ x∈S, ∃ t : k, Fin.cons t (Fin.tail x)∉S) :
    ∃ A : Poly k n, A∉vanishingIdeal k (Fin.tail '' S) ∧
      ∀ y, eval y A≠0 → {x∈S | Fin.tail x=y}.Finite := by
  obtain ⟨x,hx,t,out⟩ := nonvertex
  obtain ⟨P,hP,atPoint⟩ : ∃ P∈vanishingIdeal k S, eval (Fin.cons t (Fin.tail x)) P≠0 := by
    by_contra! h
    exact out (closed.le h)
  let T := finSuccEquiv k n P
  let A := T.eval (C t)
  have values (y : Vec k n) (u : k) : (T.map (eval y)).eval u=eval (Fin.cons u y) P := by
    have h := eval_polynomial_eval_finSuccEquiv (x:=y) P (C u)
    rw [←Polynomial.eval_map_apply,eval_C] at h
    exact h
  have specialize (y : Vec k n) : eval y A=eval (Fin.cons t y) P := by
    change eval y ((finSuccEquiv k n P).eval (C t))=_
    have h := eval_polynomial_eval_finSuccEquiv (x:=y) P (C t)
    rw [eval_C] at h
    exact h
  refine ⟨A,fun van ↦ atPoint ((specialize _).symm.trans (van _ ⟨x,hx,rfl⟩)),?_⟩
  intro y good
  have nz : T.map (eval y) ≠ 0 := fun h ↦ good ((specialize y).trans ((values y t).symm.trans (by rw [h,Polynomial.eval_zero])))
  apply ((T.map (eval y)).finite_setOfPred_isRoot nz).image (fun u ↦ Fin.cons u y) |>.subset
  rintro z ⟨inside,tail⟩
  refine ⟨z 0,?_,?_⟩
  · change (T.map (eval y)).eval (z 0)=0
    rw [values,←tail,Fin.cons_self_tail]
    exact hP z inside
  · change Fin.cons (z 0) y=z
    rw [←tail,Fin.cons_self_tail]

/-- The locus of tails with two distinct lifts is the projection of the
two marked line points with the diagonal removed. -/
theorem projectionTail_multipleLocus [IsAlgClosed k] {S : Set (Vec k (n+1))}
    (construct : ∃ b, complexity S b) :
    ∃ b, complexity {y : Vec k n | ∃ a c : k, a≠c ∧ Fin.cons a y∈S ∧ Fin.cons c y∈S} b := by
  obtain ⟨b,cs⟩ := construct
  let one := LinearMap.funLeft k k (Fin.succ : Fin (n+1) → Fin (n+2))
  let two := LinearMap.funLeft k k (Fin.cons (0 : Fin (n+2)) (fun i : Fin n ↦ i.succ.succ))
  let U : Chart k (n+2) := ⟨[],[X 0-X 1]⟩
  obtain ⟨d,bd⟩ := U.exists_bound
  let Z := (one ⁻¹' S) ∩ (two ⁻¹' S) ∩ U.carrier
  have cz := ((complexity_linearPullback one cs).inter (complexity_linearPullback two cs)).inter (Chart.complexity_carrier bd)
  let tail (i : Fin n) := i.succ.succ
  obtain ⟨e,proj⟩ := constructibleCoordinateImage_bound (n+2) n _ tail
  refine ⟨e,?_⟩
  convert proj k Z cz using 1
  ext y
  constructor
  · rintro ⟨a,c,ne,ha,hc⟩
    let z : Vec k (n+2) := Fin.cons a (Fin.cons c y : Vec k (n+1))
    refine ⟨z,⟨⟨hc,?_⟩,?_⟩,funext fun i ↦ by simp [z,tail]⟩
    · have head : two z = Fin.cons a y := by
        funext i; cases i using Fin.cases <;> rfl
      change two z∈S
      rwa [head]
    · exact ⟨by simp [U],by simpa [U,z,aeval_eq_eval,sub_ne_zero] using ne⟩
  · rintro ⟨z,⟨⟨hc,ha⟩,nz⟩,rfl⟩
    have head : (two z) = Fin.cons (z 0) (z ∘ tail) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    have rest : (one z) = Fin.cons (z 1) (z ∘ tail) := by
      funext i;cases i using Fin.cases <;> rfl
    refine ⟨z 0,z 1,?_,head ▸ ha,rest ▸ hc⟩
    have nonzero : eval z (X 0-X 1 : Poly k (n+2))≠0 := nz.2 _ (by simp [U])
    simpa only [map_sub,eval_X,sub_ne_zero] using nonzero

end DimensionGrowth
