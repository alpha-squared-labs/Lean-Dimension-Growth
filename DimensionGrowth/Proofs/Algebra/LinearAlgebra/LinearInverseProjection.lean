/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.InnerProjectionDegreeDrop
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectionSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientSpanDegreeBound
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientMarkedProjection

/-! Inner projection of an integral spanning cone when a relation linear
in the coordinate of the centre gives the inverse on a principal open. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d a c : ℕ}

omit [IsAlgClosed k] [CharZero k] in
private theorem linearInverse_mem {S : Set (Vec k (n+1))} (closed : closedCone S)
    {A B : Poly k n} (rel : ∀ x∈S,x 0*eval (Fin.tail x) A=eval (Fin.tail x) B)
    {y : Vec k n} (hy : y∈zeroLocus k (vanishingIdeal k (Fin.tail '' S))) (good : eval y A≠0) :
    Fin.cons (eval y B/eval y A) y∈S := by
  let f : Fin (n+1) → Poly k n := Fin.cons B (fun i ↦ A*X i)
  let lift := aeval (R:=k) f
  have values (v : Vec k n) (g : Poly k (n+1)) :
      eval v (lift g)=eval (Fin.cons (eval v B) (eval v A • v)) g := by
    change aeval (R:=k) v (aeval _ g)=aeval (R:=k) (Fin.cons (eval v B) (eval v A • v)) g
    rw [comp_aeval_apply]
    have eq : (fun i : Fin (n+1) ↦ aeval v (f i))=Fin.cons (eval v B) (eval v A • v) := by
      funext i
      cases i using Fin.cases <;> simp [f,aeval_eq_eval]
    rw [eq]
  have recover (x : Vec k (n+1)) (hx : x∈S) :
      Fin.cons (eval (Fin.tail x) B) (eval (Fin.tail x) A • Fin.tail x)=eval (Fin.tail x) A • x := by
    funext i
    cases i using Fin.cases with
    | zero => simpa [mul_comm] using (rel x hx).symm
    | succ i => simp [Fin.tail]
  have lifted : Fin.cons (eval y B) (eval y A • y)∈S := by
    apply closed.1.le
    intro g hg
    apply (values y g).symm.trans
    exact hy (lift g) (fun _ ⟨x,hx,eq⟩ ↦ eq ▸
      ((values (Fin.tail x) g).trans (recover x hx ▸ hg _ (closed.2 _ x hx))))
  have scale := closed.2 (eval y A)⁻¹ _ lifted
  convert scale using 1
  funext i
  cases i using Fin.cases with
  | zero => simp [div_eq_inv_mul]
  | succ i => simp [good]

omit [CharZero k] in
set_option maxHeartbeats 500000 in
theorem projectionTail_dimension_of_finiteOpen {S : Set (Vec k (n+1))} (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) {A : Poly k n}
    (proper : A∉vanishingIdeal k (Fin.tail '' S))
    (finite : ∀ y, eval y A≠0 → {x∈S | Fin.tail x=y}.Finite) :
    affineDim (Fin.tail '' S)=affineDim S := by
  classical
  let D : Poly k (n+1) := rename Fin.succ A
  let I := vanishingIdeal k S
  obtain ⟨s,hs⟩ := I.fg_of_isNoetherianRing
  let U : Chart k (n+1) := ⟨s.toList,[D]⟩
  have chart (x : Vec k (n+1)) : x∈U.carrier ↔ x∈S ∧ eval (Fin.tail x) A≠0 := by
    have eq : zeroLocus k (Ideal.span (s : Set (Poly k (n+1))))=S := hs ▸ closed.1
    rw [←eq,zeroLocus_span]
    simp only [U,Chart.carrier,Set.mem_ofPred_eq,Finset.mem_toList,List.mem_singleton,forall_eq,
      Finset.mem_coe,aeval_eq_eval,D,eval_rename]
    rfl
  have nd : D∉I := fun h ↦ proper (fun _ ⟨x,hx,eq⟩ ↦ eq ▸ (eval_rename ..).symm.trans (h _ hx))
  have dense : vanishingIdeal k U.carrier=I := le_antisymm
    (vanishingIdeal_le_prime_of_open I prime D nd _ (fun x hx h ↦ (chart x).mpr
      ⟨closed.1.le hx,fun hz ↦ h ((eval_rename ..).trans hz)⟩))
    (vanishingIdeal_anti_mono (fun x hx ↦ ((chart x).mp hx).1))
  have same : affineDim U.carrier=affineDim S := congrArg (fun J : Ideal (Poly k (n+1)) ↦
    ringKrullDim (Poly k (n+1) ⧸ J)) dense
  let f (i : Fin n) : Poly k (n+1) := X i.succ
  have fibre (y : Vec k n) : dimAtMost {x | x∈U.carrier ∧ ∀ i,eval x (f i)=y i} 0 := by
    by_cases good : eval y A≠0
    · apply dimAtMost_zero_of_finite ((finite y good).subset ?_)
      rintro x ⟨hx,h⟩
      exact ⟨((chart x).mp hx).1,funext fun i ↦ (show x i.succ=eval x (f i) from (eval_X ..).symm).trans (h i)⟩
    · left
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,h⟩
      have tail : Fin.tail x=y := funext fun i ↦ (show x i.succ=eval x (f i) from (eval_X ..).symm).trans (h i)
      exact ((chart x).mp hx).2 (tail ▸ not_ne_iff.mp good)
  obtain ⟨b,bound⟩ := U.exists_bound
  have lower := constructible_fibre_dimension U.carrier ⟨_,Chart.complexity_carrier bound⟩ f fibre
  rw [Nat.cast_zero,add_zero,same] at lower
  have sub : (fun x i ↦ eval x (f i)) '' U.carrier ⊆ Fin.tail '' S := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨x,((chart x).mp hx).1,?_⟩
    funext i
    change x i.succ=eval x (X i.succ)
    rw [eval_X]
  let L : Vec k (n+1) →ₗ[k] Vec k n := LinearMap.pi (fun i ↦ LinearMap.proj i.succ)
  exact (linearImage_affineDim_le L S).antisymm (lower.trans (affineDim_mono sub))

omit [CharZero k] in
private theorem linearInverse_dimension {S : Set (Vec k (n+1))} (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) {A B : Poly k n}
    (proper : A∉vanishingIdeal k (Fin.tail '' S))
    (rel : ∀ x∈S,x 0*eval (Fin.tail x) A=eval (Fin.tail x) B) :
    affineDim (Fin.tail '' S)=affineDim S := by
  apply projectionTail_dimension_of_finiteOpen closed prime proper
  intro y good
  apply (Set.finite_singleton (Fin.cons (eval y B/eval y A) y)).subset
  rintro x ⟨hx,tail⟩
  have head : x 0=eval y B/eval y A := (eq_div_iff good).mpr (tail ▸ rel x hx)
  change x=Fin.cons _ y
  rw [←head,←tail,Fin.cons_self_tail]

/-- A relation x₀ A=B on a spanning integral cone identifies its inner
projection birationally on A≠0. The image spans, has the same dimension,
and its actual embedded degree is strictly smaller than that of the source. -/
theorem linearInverse_innerProjection {S : Set (Vec k (n+1))} (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (spans : Submodule.span k S=⊤)
    (source : coneDegree S d a) (size : d+1+c=n) (centre : Pi.single 0 1∈S)
    {A B : Poly k n} (proper : A∉vanishingIdeal k (Fin.tail '' S))
    (rel : ∀ x∈S,x 0*eval (Fin.tail x) A=eval (Fin.tail x) B) :
    let Z := zeroLocus k (vanishingIdeal k (Fin.tail '' S))
    closedCone Z ∧ (vanishingIdeal k Z).IsPrime ∧ Submodule.span k Z=⊤ ∧
      ∃ b,coneDegree Z d b ∧ c+1≤b ∧ b<a := by
  intro Z
  let I := vanishingIdeal k S
  let T := Fin.tail '' S
  let J := vanishingIdeal k T
  let L : Vec k (n+1) →ₗ[k] Vec k n := LinearMap.pi (fun i ↦ LinearMap.proj i.succ)
  let e : Vec k (n+1) := Pi.single 0 1
  obtain ⟨pj,sp⟩ := innerProjection_imageGeometry prime spans
  let _ : J.IsPrime := pj
  have same : vanishingIdeal k Z=J := IsPrime.vanishingIdeal_zeroLocus J
  have cone : closedCone Z := by
    refine ⟨by change zeroLocus k _=zeroLocus k J; rw [same],?_⟩
    intro u y hy f hf
    let M := u • LinearMap.id (R:=k) (M:=Vec k n)
    have h : linearPullback M f∈J := by
      rintro _ ⟨x,hx,rfl⟩
      exact (eval_linearPullback ..).trans (hf _ ⟨u • x,closed.2 u x hx,rfl⟩)
    exact (eval_linearPullback M y f).symm.trans (hy _ h)
  have primeZ : (vanishingIdeal k Z).IsPrime := same.symm ▸ pj
  have full : Submodule.span k Z=⊤ := top_unique (sp ▸ Submodule.span_mono (zeroLocus_vanishingIdeal_le (k:=k) T))
  have proj := spanningCone_projectiveIdeal closed prime spans (by omega)
  have dim : affineDim T=↑(d+1) := (linearInverse_dimension closed prime proper rel).trans
    (coneDimension_of_dimDegree I proj source)
  have dimZ : affineDim Z=↑(d+1) := (congrArg (fun M : Ideal (Poly k n) ↦ ringKrullDim (Poly k n ⧸ M)) same).trans dim
  obtain ⟨b,degree,lb⟩ := spanningCone_exists_degree_ge_codimension cone primeZ full dimZ size
  have pa := spanningCone_degree_ge_codimension closed prime spans source (c:=c+1) (by omega)
  have cap := primeSet_boundaryDimension pj dim proper
  have Zproj : IsProjectiveIdeal J := same ▸ spanningCone_projectiveIdeal cone primeZ full (by omega)
  have ker : L.ker=k ∙ e := by
    apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem ..).mpr (by ext i; simp [L,e,Fin.succ_ne_zero]))
    intro x hx
    refine Submodule.mem_span_singleton.mpr ⟨x 0,?_⟩
    funext i
    cases i using Fin.cases with
    | zero => simp [e]
    | succ i => simpa [L,e,Fin.succ_ne_zero] using (congrFun (show L x=0 from hx) i).symm
  have ne : e≠0 := fun h ↦ (one_ne_zero : (1:k)≠0) (by simpa [e] using congrFun h 0)
  refine ⟨cone,primeZ,full,b,degree,lb,innerProjection_imageDegree_lt I J proj Zproj source
    (same ▸ degree) (by omega) (by omega) L e ne (closed.1.ge centre) ker
    (fun x hx ↦ zeroLocus_vanishingIdeal_le T ⟨x,closed.1.le hx,rfl⟩) _ cap ?_⟩
  intro y hy outside
  have good : eval y A≠0 := fun h ↦ outside ⟨hy,h⟩
  let x : Vec k (n+1) := Fin.cons (eval y B/eval y A) y
  refine ⟨x,⟨closed.1.ge (linearInverse_mem closed rel hy good),?_⟩,?_⟩
  · funext i
    simp [L,x]
  · rintro z ⟨hz,hzL⟩
    have tail : Fin.tail z=y := hzL
    have head : z 0=eval y B/eval y A := (eq_div_iff good).mpr (tail ▸ rel z (closed.1.le hz))
    exact (Fin.cons_self_tail z).symm.trans (by rw [head,tail])

end DimensionGrowth
