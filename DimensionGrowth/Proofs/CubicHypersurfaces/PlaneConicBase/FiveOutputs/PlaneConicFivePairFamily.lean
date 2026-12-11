/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveModel
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseCentreOutputs

/-! The two marked endpoints of `Claim.skewLinesOrConic` form a polynomial family over the
residue field. The nine matrix entries may be frozen at geometric points.
The open is exactly the complement of the marked hyperplane at each end. -/
@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth.PlaneConicFive

abbrev Parameters := 9+(4+5)
abbrev PairPoint := 4+2

def matrixCoordinates {R : Type*} (A : Matrix (Fin 3) (Fin 3) R) : Vec R 9 :=
  fun i ↦ A (finProdFinEquiv.symm i : Fin 3 × Fin 3).1 (finProdFinEquiv.symm i : Fin 3 × Fin 3).2

private def outputs {R : Type*} [CommRing R] (c : Vec R 9) (x : Vec R 4) : Vec R 5 :=
  Fin.cons (∑ i : Fin 3,x i.succ * ∑ j : Fin 3,c (finProdFinEquiv (i,j))*x j.succ) (x 0 • x)

private theorem outputs_matrix {k : Type} [Field k] (A : Mat k 3) (x : Vec k 4) :
    outputs (matrixCoordinates A) x=planeConicFiveValues A x := by
  simp [outputs,matrixCoordinates,planeConicFiveValues,quad,dot,dotProduct,mulVec,Fin.tail]

private def coords {R : Type*} (y : Vec R Parameters) : Vec R 9 := front (n:=4+5) y
private def shift {R : Type*} (y : Vec R Parameters) : Vec R 4 := front (n:=5) (back (m:=9) y)
private def freq {R : Type*} (y : Vec R Parameters) : Vec R 5 := back (m:=4) (back (m:=9) y)

private def point {R : Type*} [CommRing R] (s : Bool) (y : Vec R Parameters) (u : Vec R PairPoint) : Vec R 4 :=
  if s then front u+shift y else front u

private def mask {R : Type*} [CommRing R] (y : Vec R Parameters) (u : Vec R PairPoint) : R :=
  let b := back u 0
  let r := back u 1
  b*r*(b+r)*point false y u 0*point true y u 0

private def relation {R : Type*} [CommRing R] (y : Vec R Parameters) (u : Vec R PairPoint) : Vec R 5 :=
  back u 0 • outputs (coords y) (point false y u)+back u 1 • outputs (coords y) (point true y u)+freq y

private def coefficients {R : Type*} [CommRing R] (y : Vec R Parameters) (u : Vec R PairPoint) : Vec R (5+4) :=
  Fin.append (back u 1 • outputs (coords y) (point true y u)) (front u)

private abbrev Arity := Parameters+PairPoint
private def Y : Vec (Poly ℤ Arity) Parameters := fun i ↦ X (i.castAdd PairPoint)
private def U : Vec (Poly ℤ Arity) PairPoint := fun i ↦ X (i.natAdd Parameters)

private theorem natural {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (y : Vec R Parameters) (u : Vec R PairPoint) :
    g (mask y u)=mask (g ∘ y) (g ∘ u) ∧
    (∀ i,g (relation y u i)=relation (g ∘ y) (g ∘ u) i) ∧
    ∀ i,g (coefficients y u i)=coefficients (g ∘ y) (g ∘ u) i := by
  have pt (s) (i) : g (point s y u i)=point s (g ∘ y) (g ∘ u) i := by
    cases s <;> simp [point,shift,front,back]
  have val (s) (i : Fin 5) :
      g (outputs (coords y) (point s y u) i)=outputs (coords (g ∘ y)) (point s (g ∘ y) (g ∘ u)) i := by
    cases i using Fin.cases with
    | zero => simp [outputs,map_sum,pt,coords,front]
    | succ i => simp [outputs,pt]
  refine ⟨by simp [mask,pt,back],fun i ↦ by simp [relation,val,back,freq],fun i ↦ ?_⟩
  cases i using Fin.addCases with
  | left i => simp [coefficients,val,back]
  | right i => simp only [coefficients,Fin.append_right];rfl

private theorem read {k : Type} [Field k] (y : Vec k Parameters) (u : Vec k PairPoint) :
    let g := (eval (Fin.append y u)).comp (map (Int.castRingHom k))
    g (mask Y U)=mask y u ∧ (∀ i,g (relation Y U i)=relation y u i) ∧
    ∀ i,g (coefficients Y U i)=coefficients y u i := by
  intro g
  have hy : g ∘ Y=y := funext fun i ↦ by simp [g,Y]
  have hu : g ∘ U=u := funext fun i ↦ by simp [g,U]
  simpa only [hy,hu] using natural g Y U

private def pairTwists (k : Type) [Field k] : Twists k Parameters PairPoint (5+4) where
  domain y := {u | mask y u≠0 ∧ relation y u=0}
  phase := 0
  outputs i := map (Int.castRingHom k) (coefficients Y U i)

private theorem pairTwists_outputs {k : Type} [Field k] (y : Vec (Alg k) Parameters) (u : Vec (Alg k) PairPoint) :
    (pairTwists k).D y u=coefficients y u := by
  funext i
  change eval (Fin.append y u) (map (algebraMap k (Alg k)) (map _ _))=_
  rw [MvPolynomial.map_map,show (algebraMap k (Alg k)).comp (Int.castRingHom k)=Int.castRingHom (Alg k) from Subsingleton.elim _ _]
  exact (read y u).2.2 i

private def degrees : ℕ :=
  max 6 (max (mask Y U).totalDegree (max (Finset.univ.sup fun i ↦ (relation Y U i).totalDegree)
    (Finset.univ.sup fun i ↦ (coefficients Y U i).totalDegree)))

private theorem pairTwists_size : ∃ B,∀ (k : Type) [Field k],(pairTwists k).size B := by
  obtain ⟨B,size⟩ := polynomialTwists_size Parameters PairPoint (5+4) (Arity+degrees+1) degrees
  refine ⟨B,fun k _ ↦ ?_⟩
  let K := Alg k
  let lift (P : Poly ℤ Arity) := map (Int.castRingHom K) P
  let chart : Chart K Arity := ⟨List.ofFn (fun i ↦ lift (relation Y U i)),[lift (mask Y U)]⟩
  have drop (F : Type) [Field F] (P : Poly ℤ Arity) :
      (map (Int.castRingHom F) P).totalDegree≤P.totalDegree := Finset.sup_mono (support_map_subset _ _)
  have d₁ : (mask Y U).totalDegree≤degrees := (le_max_left ..).trans (le_max_right ..)
  have d₂ (i) : (relation Y U i).totalDegree≤degrees :=
    (Finset.le_sup (f:=fun i ↦ (relation Y U i).totalDegree) (Finset.mem_univ i)).trans
      (((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..))
  have d₃ (i) : (coefficients Y U i).totalDegree≤degrees :=
    (Finset.le_sup (f:=fun i ↦ (coefficients Y U i).totalDegree) (Finset.mem_univ i)).trans
      (((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..))
  have bounded : chart.bounded degrees := by
    refine ⟨by simp only [chart,List.length_ofFn,List.length_cons,List.length_nil]; exact le_max_left ..,?_⟩
    intro P mem
    simp only [chart,List.mem_append,List.mem_ofFn,List.mem_singleton] at mem
    rcases mem with ⟨i,rfl⟩|rfl
    · exact (drop K _).trans (d₂ _)
    · exact (drop K _).trans d₁
  have whole : joint (pairTwists k).domain=chart.carrier := by
    ext w
    let y : Vec K Parameters := front w
    let u : Vec K PairPoint := back w
    have eq := read y u
    rw [show Fin.append y u=w from Fin.append_castAdd_natAdd] at eq
    change (mask y u≠0 ∧ relation y u=0) ↔ (∀ P∈chart.equations,eval w P=0) ∧ ∀ P∈chart.inequations,eval w P≠0
    have m : eval w (lift (mask Y U))=mask y u := eq.1
    have r (i) : eval w (lift (relation Y U i))=relation y u i := eq.2.1 i
    simp only [chart,List.forall_mem_ofFn_iff,List.mem_singleton,forall_eq,m,r,funext_iff,Pi.zero_apply]
    exact and_comm
  apply size k _ rfl (whole ▸ Chart.complexity_carrier bounded) (by simp [pairTwists]) (fun i ↦ (drop k _).trans (d₃ i))
  intro σ y u
  have val := natural σ.toRingHom y u
  change (_≠0 ∧ _=0) ↔ (_≠0 ∧ _=0)
  have ev : relation (extendVec σ.toRingHom y) (extendVec σ.toRingHom u)=σ ∘ relation y u := funext fun i ↦ (val.2.1 i).symm
  have mv : mask (extendVec σ.toRingHom y) (extendVec σ.toRingHom u)=σ (mask y u) := val.1.symm
  rw [mv,ev]
  simp [funext_iff]

/-- Forget the conic output at a matrix parameter. The last four output
quadrics give the independent system x₀xᵢ. Both marked endpoints map
into its nonzero-output locus, so ENDPOINT applies on this larger fibre. -/
private theorem pairTwists_finite (endpoint : Claim.endpointInjection) (k : Type) [Field k] :
    (pairTwists k).finiteFibres := by
  let K := Alg k
  let M := planeBase_centreOutputs (0 : Poly K 3) (isHomogeneous_zero _ _ _)
  have value (x : Vec K 4) : M.mapValue x=x 0 • x := planeBase_centreOutputs_value _ _ x
  intro y w
  let p := shift y
  let v := Fin.tail (freq y)
  have inside (u : Vec K PairPoint) (hu : u∈(pairTwists k).domain y) : u∈twoEndpointFiber M p v := by
    obtain ⟨keep,relation⟩ := hu
    change mask y u≠0 at keep
    simp only [mask,mul_ne_zero_iff] at keep
    have live (x : Vec K 4) (h : x 0≠0) : M.mapValue x≠0 := by
      rw [value]
      exact fun hz ↦ mul_ne_zero h h (congrFun hz 0)
    refine ⟨mul_ne_zero (mul_ne_zero keep.1.1.1.1 keep.1.1.1.2) keep.1.1.2,live _ keep.1.2,live _ keep.2,?_⟩
    rw [value,value]
    funext i
    have hit := congrFun relation i.succ
    change _ + _ + freq y i.succ=0 at hit
    exact eq_neg_of_add_eq_zero_left hit
  apply Set.Subsingleton.finite
  intro u hu t ht
  apply (endpoint K 4 4 M p v).1 (inside u hu.1) (inside t ht.1)
  have equal : coefficients y u=coefficients y t := (pairTwists_outputs y u).symm.trans
    (hu.2.trans (ht.2.symm.trans (pairTwists_outputs y t)))
  apply Prod.ext
  · change back u 1 • M.mapValue (front u+p)=back t 1 • M.mapValue (front t+p)
    rw [value,value]
    funext i
    simpa only [coefficients,Fin.append_left,Pi.smul_apply,outputs,Fin.cons_succ,point,ite_true]
      using congrFun equal (i.succ.castAdd 4)
  · change front (n:=2) u=front t
    exact funext fun i ↦ by simpa only [coefficients,Fin.append_right] using congrFun equal (i.natAdd 5)

end DimensionGrowth.PlaneConicFive
