/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FiniteProjectionGenericFibre
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientMarkedProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientSpanDegreeBound
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarChartFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.FlatTripleSections
import Mathlib.Algebra.MvPolynomial.Funext

/-! Degree-many distinct points in a prescribed Grassmann open. The centre
of a finite projection is chosen inside one graph. Its fibres then sweep a
pencil of graphs through that centre while retaining one fixed pivot. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n s : ℕ}

private def graphPencilMatrix (e : Fin 4 ⊕ Fin s ≃ Fin n) (W : Fin (4*s) → ℤ) :
    Matrix (Fin (s+1)) (Fin n) ℤ := fun t l ↦ Fin.cases
      (if l=e (.inl 0) then 1 else 0)
      (fun j ↦ Sum.elim (fun i ↦ -W (finProdFinEquiv (i,j))) (fun h ↦ if h=j then 1 else 0) (e.symm l)) t

private theorem graphPencilMatrix_head (e : Fin 4 ⊕ Fin s ≃ Fin n) (W : Fin (4*s) → ℤ) (x : Vec k n) :
    intMap (graphPencilMatrix e W) x 0=x (e (.inl 0)) := by
  classical
  simp [intMap,graphPencilMatrix,ite_mul]

private theorem graphPencilMatrix_tail (e : Fin 4 ⊕ Fin s ≃ Fin n) (W : Fin (4*s) → ℤ) (x : Vec k n) (j : Fin s) :
    intMap (graphPencilMatrix e W) x j.succ=
      x (e (.inr j)) - ∑ i, x (e (.inl i))*(W (finProdFinEquiv (i,j)):k) := by
  classical
  rw [intMap,←e.sum_comp (fun l ↦ ((graphPencilMatrix e W j.succ l : ℤ):k)*x l),Fintype.sum_sum_type]
  simp [graphPencilMatrix,ite_mul,mul_comm,sub_eq_add_neg,add_comm]

private def pencilGraph (W : Vec k (4*s)) (b : Vec k s) (l : Fin (4*s)) : k :=
  W l + if (finProdFinEquiv.symm l).1=0 then b (finProdFinEquiv.symm l).2 else 0

private theorem pencilGraph_mem (e : Fin 4 ⊕ Fin s ≃ Fin n) (W : Fin (4*s) → ℤ)
    (x : Vec k n) (c : k) (b : Vec k s) (val : intMap (graphPencilMatrix e W) x=Fin.cons c (c • b)) :
    x∈chartSection e (pencilGraph (fun j ↦ (W j:k)) b) := by
  classical
  have head := (graphPencilMatrix_head e W x).symm.trans (congrFun val 0)
  change x (e (.inl 0))=c at head
  intro j
  have tail := (graphPencilMatrix_tail e W x j).symm.trans (congrFun val j.succ)
  change _ = c*b j at tail
  simpa [pencilGraph,Finset.sum_add_distrib,mul_add,mul_ite,head] using
    (show (∑ i, x (e (.inl i))*(W (finProdFinEquiv (i,j)):k))+c*b j=x (e (.inr j)) by linear_combination -tail)

private theorem pencilGraph_open [Infinite k] (W : Vec k (4*s)) (A : Poly k (4*s))
    (hit : eval W A≠0) (D : Poly k (s+1)) (nonzero : D≠0) :
    ∃ (c : k) (b : Vec k s), c≠0 ∧ eval (Fin.cons c (c • b)) D≠0 ∧ eval (pencilGraph W b) A≠0 := by
  classical
  have point {m : ℕ} (g : Poly k m) (ng : g≠0) : ∃ x, eval x g≠0 := by
    by_contra! all
    exact ng (MvPolynomial.funext fun x ↦ (all x).trans (map_zero _).symm)
  obtain ⟨y,good⟩ := point (D*X 0) (mul_ne_zero nonzero (X_ne_zero 0))
  rw [map_mul,eval_X,mul_ne_zero_iff] at good
  let c := y 0
  let test (i : Fin (4*s)) : Poly k s := C (W i) +
    if (finProdFinEquiv.symm i).1=0 then X (finProdFinEquiv.symm i).2 else 0
  let vals : Fin (s+1) → Poly k s := Fin.cons (C c) (fun i ↦ C c * X i)
  have testEval (b : Vec k s) : eval b (aeval test A)=eval (pencilGraph W b) A := by
    change aeval b (aeval test A)=_
    rw [comp_aeval_apply,aeval_eq_eval]
    congr 2
    funext i
    by_cases h : (finProdFinEquiv.symm i).1=0
    · simp only [test,pencilGraph,h,ite_true,map_add,aeval_C,aeval_X,Algebra.algebraMap_self_apply]
    · simp only [test,pencilGraph,h,ite_false,map_add,aeval_C,map_zero,Algebra.algebraMap_self_apply]
  have fibreEval (b : Vec k s) : eval b (aeval vals D)=eval (Fin.cons c (c • b)) D := by
    change aeval b (aeval vals D)=_
    rw [comp_aeval_apply,aeval_eq_eval]
    congr 2
    funext i
    cases i using Fin.cases <;> simp [vals]
  have nt : aeval test A ≠ 0 := by
    intro hz
    have keep : pencilGraph W (0 : Vec k s)=W := by funext i; simp [pencilGraph]
    exact hit (by rw [←keep,←testEval,hz,map_zero])
  have nv : aeval vals D ≠ 0 := by
    intro hz
    have rev : Fin.cons c (c • (c⁻¹ • Fin.tail y))=y := by
      rw [smul_inv_smul₀ good.2,Fin.cons_self_tail]
    exact good.1 (by rw [←rev,←fibreEval,hz,map_zero])
  obtain ⟨b,hb⟩ := point (aeval vals D * aeval test A) (mul_ne_zero nv nt)
  rw [map_mul,mul_ne_zero_iff,fibreEval,testEval] at hb
  exact ⟨c,b,good.2,hb⟩

/-- For a spanning integral cone, the coordinate hyperplane through
the first pivot is a proper boundary. General integer graphs miss its
nonzero points and can be required to meet a prescribed principal open. -/
private theorem pencilGraph_centre [IsAlgClosed k] [CharZero k] {Z : Set (Vec k n)}
    (e : Fin 4 ⊕ Fin s ≃ Fin n) (positive : 0<s) (closed : closedCone Z)
    (prime : (vanishingIdeal k Z).IsPrime) (spans : Submodule.span k Z=⊤)
    (dim : affineDim Z=↑(s+1)) (A : Poly k (4*s)) (nonzero : A≠0) :
    ∃ W : Fin (4*s) → ℤ, eval (fun i ↦ (W i:k)) A≠0 ∧
      ∀ x∈Z, intMap (graphPencilMatrix e W) x=0 → x=0 := by
  classical
  let i := e (.inl 0)
  let B := {x∈Z | x i=0}
  have algebraic : zeroLocus k (vanishingIdeal k Z)=Z := closed.1
  have proper : X i ∉ vanishingIdeal k Z := by
    intro h
    let l : Vec k n →ₗ[k] k := LinearMap.proj i
    have sub : Submodule.span k Z ≤ l.ker := Submodule.span_le.mpr fun x hx ↦
      (show x i=0 from (aeval_X x i).symm.trans (h x hx))
    have impossible : l (Pi.single i 1)=0 := sub (spans ▸ Submodule.mem_top)
    simp [l] at impossible
  have small : dimAtMost B s := by
    simpa only [algebraic,eval_X,B] using primeSet_boundaryDimension prime dim proper
  obtain ⟨E,gen⟩ := (vanishingIdeal k Z).fg_of_isNoetherianRing
  let U : Chart k n := ⟨X i :: E.toList,[]⟩
  have carrier : U.carrier=B := by
    change U.carrier={x∈Z | x i=0}
    rw [←algebraic,←gen,zeroLocus_span]
    ext x
    simp [U,Chart.carrier,aeval_eq_eval,and_comm]
  obtain ⟨b,bound⟩ := U.exists_bound
  obtain ⟨_,test⟩ := graphSection_fibrePolynomial 3 s n b 0 positive
  obtain ⟨D,nD,_,avoid⟩ := test k U e bound (by rw [carrier,Nat.add_zero]; exact small)
  obtain ⟨u,hit⟩ := boundedPolynomialValue (A*D) (mul_ne_zero nonzero nD) le_rfl
  rw [map_mul,mul_ne_zero_iff] at hit
  let W (j : Fin (4*s)) : ℤ := (u j).val
  have cast (j) : (W j:k)=((u j).val:k) := by simp [W]
  refine ⟨W,by simpa only [cast] using hit.1,fun x hx zero ↦ ?_⟩
  have head : x i=0 := (graphPencilMatrix_head e W x).symm.trans (congrFun zero 0)
  have member : x∈chartSection e (fun j ↦ ((u j).val:k)) := by
    intro j
    have tail := (graphPencilMatrix_tail e W x j).symm.trans (congrFun zero j.succ)
    exact (by simpa only [cast] using (sub_eq_zero.mp tail).symm)
  by_contra nz
  obtain ⟨j,nj⟩ := Function.ne_iff.mp nz
  apply puncturedLine_positiveDim _ x j nj _ (avoid _ hit.2)
  intro t _
  rw [←chartSectionMap_range] at member
  refine ⟨carrier.symm ▸ (show t • x∈B from ⟨closed.2 t x hx,by change t*x i=0; rw [head,mul_zero]⟩),?_⟩
  rw [←chartSectionMap_range]
  exact Submodule.smul_mem _ t member

/-- In any prescribed nonempty principal open of the Grassmann chart
there is a three-space containing degree-many distinct normalized points
of the actual cone. The finite list avoids any given lower-dimensional
subset. All marks have the same nonzero first pivot. -/
theorem grassmannOpen_degreePoints [IsAlgClosed k] [CharZero k] {Z : Set (Vec k n)}
    (e : Fin 4 ⊕ Fin s ≃ Fin n) (positive : 0<s) (closed : closedCone Z)
    (prime : (vanishingIdeal k Z).IsPrime) (spans : Submodule.span k Z=⊤)
    {δ : ℕ} (degree : coneDegree Z s δ) (dpos : 0<δ) (A : Poly k (4*s)) (nonzero : A≠0)
    (E : Set (Vec k n)) (small : dimAtMost E s) :
    ∃ (W : Vec k (4*s)) (c : k) (T : Finset (Vec k n)), eval W A≠0 ∧ c≠0 ∧ T.card=δ ∧
      ∀ v∈T, v∈Z ∧ v∉E ∧ v∈chartSection e W ∧ v (e (.inl 0))=c := by
  have size : 4+s=n := by simpa using Fintype.card_congr e
  have proj := spanningCone_projectiveIdeal closed prime spans (by omega)
  have dim := coneDimension_of_dimDegree _ proj degree
  obtain ⟨W,hit,centre⟩ := pencilGraph_centre e positive closed prime spans dim A nonzero
  let M := graphPencilMatrix e W
  let R := (M.map (Int.castRingHom k)).mulVecLin
  obtain ⟨D,nD,marks⟩ := finiteProjection_genericDegreePoints _ proj degree dpos M
    (fun x hx ↦ centre x (closed.1 ▸ hx))
  have dimImage := (linearImage_affineDim_le R E).trans (affineDim_le_of_dimAtMost small)
  obtain ⟨g,ng,van⟩ := coordinate_equation_of_dimension _ (dimAtMost_of_affineDim_le _ dimImage)
    (Nat.lt_succ_self s) id
  obtain ⟨c,b,nc,openFibre,openGraph⟩ := pencilGraph_open _ A hit (D*g) (mul_ne_zero nD ng)
  rw [map_mul,mul_ne_zero_iff] at openFibre
  obtain ⟨T,card,on⟩ := marks _ openFibre.1
  refine ⟨_,c,T,openGraph,nc,card,fun v hv ↦ ?_⟩
  obtain ⟨vz,val⟩ := on v hv
  have avoid : v ∉ E := fun bad ↦ openFibre.2 (by simpa using van _ ⟨v,bad,(show R v=_ from val)⟩)
  exact ⟨closed.1 ▸ vz,avoid,pencilGraph_mem e W v c b val,
    (graphPencilMatrix_head e W v).symm.trans (congrFun val 0)⟩

end DimensionGrowth
