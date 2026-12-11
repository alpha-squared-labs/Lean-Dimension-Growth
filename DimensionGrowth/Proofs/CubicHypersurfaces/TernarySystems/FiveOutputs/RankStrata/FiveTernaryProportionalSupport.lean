/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryProportionalTrace
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointGeometricSlice
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Exceptional frequencies for both pieces of the square-centre
proportional trace. The base consists of a displacement and one scalar.
The two frequency equations on either piece are independent. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

def squareProportionalTests {R : Type} [CommRing R] (interior : Bool) (κ μ : R)
    (p : Vec R 3) (c : Vec R 5) (l : Vec R 3) : Vec R 2 :=
  let m := ∑ i,c i*ternarySquareCentreMap p i
  let d := ∑ i,l i*p i
  if interior then ![d-μ*m,l 2-μ*(c 3*p 0+c 4*p 1)] else ![m+κ*(p 2)^3,d-μ*κ*(p 2)^3]

private def projectTests {k : Type} [Field k] (interior : Bool) (μ : k) : Vec k 3 →ₗ[k]
    Vec k 2 where
  toFun t := if interior then ![t 1,t 2] else ![t 0,t 1+μ*t 0]
  map_add' x y := by cases interior <;> funext i <;> fin_cases i <;> simp <;> try ring
  map_smul' a x := by cases interior <;> funext i <;> fin_cases i <;> simp <;> try ring

private theorem projectTests_onto {k : Type} [Field k] (interior : Bool) (μ : k) :
    Function.Surjective (projectTests interior μ) := by
  intro y
  cases interior
  · exact ⟨![y 0,y 1-μ*y 0,0],funext fun i ↦ by fin_cases i <;> simp [projectTests]⟩
  · exact ⟨![0,y 0,y 1],funext fun i ↦ by fin_cases i <;> rfl⟩

theorem fiveTernary_proportional_frequency_dimension {k : Type} [Field k] [Infinite k]
    (interior : Bool) (κ μ : k) (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0) :
    dimAtMost {w : Vec k (5+3) | squareProportionalTests interior κ μ p (front w) (back w)=0} 6 :=
        by
  let L := (projectTests interior μ).comp (squareCentrePhaseCoefficientMap p μ 0)
  let t : Vec k 2 := if interior then 0 else ![-κ*(p 2)^3,μ*κ*(p 2)^3]
  have onto := (projectTests_onto interior μ).comp
      (fiveTernary_exceptionalPhaseCoefficient_onto p P μ 0)
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr
      (show Function.Surjective L from onto),finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  apply dimAtMost_subset (T:={w | L w=t}) _ ?_
  · intro w hz
    have h₀ := congrFun (show squareProportionalTests interior κ μ p (front w) (back w)=0 from hz) 0
    have h₁ := congrFun (show squareProportionalTests interior κ μ p (front w) (back w)=0 from hz) 1
    cases interior <;> funext i <;> fin_cases i <;>
      simp [L, t, projectTests, squareCentrePhaseCoefficientMap, squareProportionalTests, dot,
        squareCentreMixedCoefficient] at h₀ h₁ ⊢ <;>
      first | assumption | linear_combination h₀ | linear_combination h₁
  · have dl := affineLinearFibre_dimension L t
    simpa only [show finrank k L.ker=6 by omega] using dl

def squareSourceTests {R : Type} [CommRing R] (interior : Bool) (κ : R) (z : Vec R ((3+1)+(5+3))) :=
  squareProportionalTests interior κ (back (m:=3) (n:=1) (front z) 0) (front (n:=1) (front z))
    (front (n:=3) (back z)) (back (m:=5) (back z))

private theorem mapTests {R E : Type} [CommRing R] [CommRing E] (φ : R →+* E)
    (interior : Bool) (κ : R) (z : Vec R ((3+1)+(5+3))) (j : Fin 2) :
    φ (squareSourceTests interior κ z j)=squareSourceTests interior (φ κ) (φ ∘ z) j := by
  cases interior <;> fin_cases j <;>
    simp [squareSourceTests, squareProportionalTests, ternarySquareCentreMap, front, back,
      Fin.sum_univ_succ]

def proportionalChart {k : Type} [Field k] (interior : Bool) (κ : k) (i : Fin 2) : Chart k 12 :=
  ⟨List.ofFn (squareSourceTests interior (C κ) X),[X ((i.castSucc.castAdd 1).castAdd 8)]⟩

private theorem proportionalChart_mem {k : Type} [Field k] (interior : Bool) (κ : k) (i : Fin 2)
    (z : Vec k ((3+1)+(5+3))) :
    z∈(proportionalChart interior κ i).carrier ↔
      squareSourceTests interior κ z=0 ∧ z ((i.castSucc.castAdd 1).castAdd 8)≠0 := by
  have value (j : Fin 2) : eval z (squareSourceTests interior (C κ) X j)=squareSourceTests
      interior κ z j := by
    simpa [Function.comp_def] using mapTests (eval z) interior (C κ) X j
  simp [proportionalChart,Chart.carrier,funext_iff,value]

private theorem proportionalChart_bound : ∃ B,∀ (k : Type) [Field k] (t : Bool) (κ : k) (i : Fin 2),
    (proportionalChart t κ i).bounded B := by
  let U (j : Bool×Fin 2) := squareSourceTests j.1 (C Polynomial.X : Poly (Polynomial ℤ) 12) X j.2
  let d := Finset.univ.sup (fun j ↦ (U j).totalDegree)
  refine ⟨3+d,?_⟩
  intro k _ t κ i
  let φ : Polynomial ℤ →+* k := Polynomial.eval₂RingHom (Int.castRingHom k) κ
  have deg (j : Fin 2) : (squareSourceTests t (C κ : Poly k 12) X j).totalDegree≤d := by
    have spec : map φ (U (t,j))=squareSourceTests t (C κ) X j := by
      simpa [U,φ,Function.comp_def] using mapTests (map φ) t
          (C Polynomial.X : Poly (Polynomial ℤ) 12) X j
    rw [←spec,totalDegree]
    exact (Finset.sup_mono (support_map_subset φ _)).trans
      (Finset.le_sup (f:=fun u ↦ (U u).totalDegree) (Finset.mem_univ (t,j)))
  refine ⟨by simp [proportionalChart],?_⟩
  intro f mem
  rcases (show (∃ j,f=squareSourceTests t (C κ) X j) ∨ f=X ((i.castSucc.castAdd 1).castAdd 8) by
    simpa [proportionalChart,eq_comm,or_assoc] using mem) with ⟨j,rfl⟩|rfl
  · exact (deg j).trans (by omega)
  · rw [totalDegree_X];omega

def proportionalBaseMap {R : Type} [CommRing R] (z : Vec R ((3+1)+(5+3))) : Vec R (8+8) :=
  let p : Vec R 3 := front (n:=1) (front z)
  let μ := back (m:=3) (n:=1) (front z) 0
  Fin.append (Fin.append p (fun i ↦ μ*ternarySquareCentreMap p i)) (back z)

private theorem mapBase {R E : Type} [CommRing R] [CommRing E] (φ : R →+* E)
    (z : Vec R ((3+1)+(5+3))) (i : Fin (8+8)) :
    φ (proportionalBaseMap z i)=proportionalBaseMap (φ ∘ z) i := by
  cases i using Fin.addCases with
  | right i => simp only [proportionalBaseMap,Fin.append_right];rfl
  | left j =>
    change Fin (3+5) at j
    cases j using Fin.addCases with
    | left i => simp only [proportionalBaseMap,Fin.append_left];rfl
    | right i =>
      simp only [proportionalBaseMap,Fin.append_left,Fin.append_right,map_mul]
      fin_cases i <;> simp [ternarySquareCentreMap,front,back]

/-- The actual joined set of proportional parameters for one chart.
The first eight coordinates are (p,v), the others are (c,l). -/
def squareProportionalSupport {k : Type} [Field k] (t : Bool) (κ : k) (i : Fin 2) : Set
    (Vec k (8+8)) :=
  proportionalBaseMap '' (proportionalChart t κ i).carrier

private theorem supportImage {k : Type} [Field k] (t : Bool) (κ : k) (i : Fin 2) :
    squareProportionalSupport t κ i=parametrizedImage (proportionalChart t κ i).carrier
      (proportionalBaseMap (fun i : Fin 12 ↦ (X (i.castAdd 0) : Poly k (12+0)))) := by
  let Q := proportionalBaseMap (fun j : Fin 12 ↦ (X (j.castAdd 0) : Poly k (12+0)))
  have read (x : Vec k 12) (y : Vec k 0) :
      (fun j ↦ eval (Fin.append x y) (Q j))=proportionalBaseMap x := by
    funext j
    simpa only [Function.comp_def,eval_X,Fin.append_left,Q] using
      mapBase (eval (Fin.append x y)) (fun j : Fin 12 ↦ (X (j.castAdd 0) : Poly k (12+0))) j
  ext z
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨x,h,Fin.elim0,read x _⟩
  · rintro ⟨x,h,y,rfl⟩
    exact ⟨x,h,(read x y).symm⟩

theorem fiveTernary_proportional_support : ∃ B,∀ (k : Type) [Field k] [IsAlgClosed k]
    (t : Bool) (κ : k) (i : Fin 2), complexity (squareProportionalSupport t κ i) B ∧
      codimAtLeast (squareProportionalSupport t κ i) 6 := by
  obtain ⟨b,bounded⟩ := proportionalChart_bound
  let Q := proportionalBaseMap (fun i : Fin 12 ↦ (X (i.castAdd 0) : Poly ℤ (12+0)))
  let d := Finset.univ.sup (fun i ↦ (Q i).totalDegree)
  obtain ⟨B,uniform⟩ := parametrizedImage_complexity 12 0 16 (12+b+1) d
  refine ⟨B,?_⟩
  intro k _ _ t κ i
  have complexity := Chart.complexity_carrier (bounded k t κ i)
  rw [supportImage]
  refine ⟨uniform k _ _ complexity (fun i ↦ ?_),Or.inr ⟨by decide,?_⟩⟩
  · let φ := Int.castRingHom k
    have spec := mapBase (map φ) (fun j : Fin 12 ↦ (X (j.castAdd 0) : Poly ℤ (12+0))) i
    simp only [Function.comp_def,map_X] at spec
    rw [←spec,totalDegree]
    exact (Finset.sup_mono (support_map_subset φ _)).trans
      (Finset.le_sup (f:=fun u ↦ (Q u).totalDegree) (Finset.mem_univ i))
  · have base : dimAtMost (Set.univ : Set (Vec k 4)) 4 := dimAtMost_of_affineDim_le _
      (by rw [affineDim_univ])
    have dim := incidence_dimension_over_head (m:=4) (n:=8) (a:=4) (d:=6)
      (proportionalChart t κ i).carrier complexity _ base (fun _ _ ↦ Set.mem_univ _) (fun y ↦ ?_)
    · apply (parametrizedImage_dimension _ _).trans
      simpa only [Nat.cast_zero,add_zero] using (affineDim_le_of_dimAtMost (d:=10) dim)
    · let p : Vec k 3 := front (n:=1) y
      let μ := back (m:=3) (n:=1) y 0
      have test (w : Vec k (5+3)) : Fin.append y w∈(proportionalChart t κ i).carrier ↔
          squareProportionalTests t κ μ p (front w) (back w)=0 ∧ p i.castSucc≠0 := by
        rw [proportionalChart_mem]
        simp only [squareSourceTests,show front (Fin.append y w)=y from funext
            (Fin.append_left y w),
          show back (Fin.append y w)=w from funext (Fin.append_right y w),Fin.append_left]
        rfl
      by_cases nz : p i.castSucc≠0
      · have h : p 0≠0 ∨ p 1≠0 := by fin_cases i <;> tauto
        exact dimAtMost_subset (fun w hw ↦ ((test w).mp hw).1)
            (fiveTernary_proportional_frequency_dimension t κ μ p h)
      · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ nz ((test w).mp hw).2)

theorem squareProportionalSupport_mem {k : Type} [Field k] (t : Bool) (κ μ : k)
    (p : Vec k 3) (c : Vec k 5) (l : Vec k 3) (i : Fin 2)
    (active : p i.castSucc≠0) (bad : squareProportionalTests t κ μ p c l=0) :
    Fin.append (Fin.append p (squareCentreFrequency p μ 0))
        (Fin.append c l)∈squareProportionalSupport t κ i := by
  let y := Fin.append p ![μ]
  let w := Fin.append c l
  let z := Fin.append y w
  have head : front z=y := funext (Fin.append_left y w)
  have tail : back z=w := funext (Fin.append_right y w)
  have hp : front y=p := funext (Fin.append_left p ![μ])
  have hm : back (m:=3) (n:=1) y 0=μ := Fin.append_right p ![μ] 0
  refine ⟨z,(proportionalChart_mem t κ i z).mpr ⟨?_,?_⟩,?_⟩
  · simpa only [squareSourceTests,head,tail,hp,hm,show front w=c from funext (Fin.append_left c l),
      show back w=l from funext (Fin.append_right c l)] using bad
  · simpa only [z,y,Fin.append_left] using active
  · simp only [proportionalBaseMap,head,tail,hp,hm]
    apply congrArg (fun v : Vec k 5 ↦ Fin.append (Fin.append p v) w)
    funext j;fin_cases j <;> simp [squareCentreFrequency,ternarySquareCentreMap] <;> ring

private theorem proportionalSupport_map {k E : Type} [Field k] [Field E] (φ : k →+* E)
    (t : Bool) (κ : k) (i : Fin 2) {u : Vec k 16} (hit : u∈squareProportionalSupport t κ i) :
    extendVec φ u∈squareProportionalSupport t (φ κ) i := by
  obtain ⟨z,hz,rfl⟩ := hit
  obtain ⟨eq,nz⟩ := (proportionalChart_mem t κ i z).mp hz
  refine ⟨φ ∘ z,(proportionalChart_mem t (φ κ) i _).mpr ⟨?_,(map_ne_zero φ).mpr nz⟩,
    funext fun j ↦ (mapBase φ z j).symm⟩
  funext j
  rw [←mapTests,eq,Pi.zero_apply,map_zero,Pi.zero_apply]

/-- On the actual rational trace the proportional locus costs O(q^(3/2))
outside the four fixed geometric charts of codimension six. The charts
are chosen before the additive character. -/
theorem fiveTernary_proportional_geometric_bound {k : Type} [Field k] [Fintype k] [NeZero (2:k)]
    (p3 : ringChar k≠3) (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5)
    (defined : ∀ i,M.outputs i=geometric (H.outputs i))
        (model : ∀ x,H.mapValue x=ternarySquareCentreMap x)
    (κ : k) (res : ∀ x,eval x H.residual=κ*(x 2)^3) (p : Vec k 3) (P : p 0≠0 ∨ p 1≠0)
    (μ : k) (c : Vec k 5) (l : Vec k 3) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    let y := Fin.append p (squareCentreFrequency p μ 0)
    let w := Fin.append c l
    let φ := algebraMap k (Alg k)
    let q := residueSize k
    (∀ (t : Bool) (i : Fin 2),¬geomGrid (squareProportionalSupport t (φ κ) i) (Fin.append y w)) →
      ‖twoEndpointTrace H M ψ y w‖≤q*(8+2*Real.sqrt q) ∧
      (κ=0 → ‖twoEndpointTrace H M ψ y w‖≤9*q) := by
  intro y w φ q outside
  obtain ⟨i,nz⟩ : ∃ i : Fin 2,p i.castSucc≠0 := P.elim (fun h ↦ ⟨0,h⟩) (fun h ↦ ⟨1,h⟩)
  have active (t : Bool) : squareProportionalTests t κ μ p c l≠0 := fun zero ↦ outside t i
    (proportionalSupport_map φ t κ i (squareProportionalSupport_mem t κ μ p c l i nz zero))
  apply (fiveTernary_proportional_trace_bounds p3 H M defined model κ res p P μ c l ψ nt).2
  · by_contra! h
    apply active false
    funext j; fin_cases j <;> first | exact h.1 | exact h.2
  · by_contra! h
    apply active true
    funext j;fin_cases j <;> first | exact h.2.2.1 | exact h.2.2.2

end DimensionGrowth
