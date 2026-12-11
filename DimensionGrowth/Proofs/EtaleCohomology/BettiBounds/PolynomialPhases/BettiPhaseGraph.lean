/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiGeometricFibres
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarKernelPairs
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines

/-! The joint graph of the additive phase and its quadratic unit on a geometric
fibre. Its two extra coordinates have singleton fibres over the original domain. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth
namespace BettiPhaseGraph

variable {K : Type} [Field K] {n : ℕ}

def graph (S : Set (Vec K n)) (v u : Vec K n → K) : Set (Vec K (n+2)) :=
  {y | front y ∈ S ∧ back (m := n) y = ![v (front y), u (front y)]}

variable (S : Set (Vec K n)) (v u : Vec K n → K)

def sectionPoint (x : Vec K n) : Vec K (n+2) := Fin.append x ![v x,u x]

omit [Field K] in
theorem front_section (x : Vec K n) : front (sectionPoint v u x) = x :=
  funext (Fin.append_left x ![v x,u x])

omit [Field K] in
theorem section_mem (x : Vec K n) (hx : x ∈ S) : sectionPoint v u x ∈ graph S v u := by
  change front (sectionPoint v u x) ∈ S ∧ back (sectionPoint v u x) = _
  rw [front_section]
  exact ⟨hx,funext (Fin.append_right x ![v x,u x])⟩

omit [Field K] in
theorem section_front {y : Vec K (n+2)} (hy : y ∈ graph S v u) :
    sectionPoint v u (front y) = y := by
  funext i
  cases i using Fin.addCases with
  | left j => exact Fin.append_left ..
  | right j => exact (Fin.append_right ..).trans (congrFun hy.2.symm j)

/-- On a regular phase locus the inverse of projection has regular coordinate
functions, even when the last two functions have only local presentations. -/
theorem section_regular (rv : regOn S v) (ru : regOn S u) (i : Fin (n+2)) :
    regOn S (fun x ↦ sectionPoint v u x i) := by
  cases i using Fin.addCases with
  | left i =>
    change regOn S (fun x ↦ Fin.append x ![v x,u x] (i.castAdd 2))
    simp only [Fin.append_left]
    intro x _
    exact ⟨X i,1,by simp,fun y _ _ ↦ by simp⟩
  | right i =>
    change regOn S (fun x ↦ Fin.append x ![v x,u x] (i.natAdd n))
    simp only [Fin.append_right]
    fin_cases i
    · exact rv
    · exact ru

theorem dimension_le [IsAlgClosed K] (cx : ∃ b, complexity (graph S v u) b) :
    affineDim (graph S v u) ≤ affineDim S := by
  let f (i : Fin n) : Poly K (n+2) := X (i.castAdd 2)
  have project (y : Vec K (n+2)) : (fun i ↦ eval y (f i)) = front y := by
    funext i; simp [f,front]
  have img : (fun y i ↦ eval y (f i)) '' graph S v u = S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change (fun i ↦ eval y (f i)) ∈ S
      rw [project y]
      exact hy.1
    · intro hx
      exact ⟨sectionPoint v u x,section_mem S v u x hx,(project _).trans (front_section v u x)⟩
  have fibres (x : Vec K n) : dimAtMost {y | y ∈ graph S v u ∧ ∀ i, eval y (f i) = x i} 0 := by
    apply dimAtMost_zero_of_finite
    apply (Set.finite_singleton (sectionPoint v u x)).subset
    rintro y ⟨hy,coords⟩
    have eq : front y = x := (project y).symm.trans (funext coords)
    exact Set.mem_singleton_iff.mpr ((section_front S v u hy).symm.trans (congrArg (sectionPoint v u) eq))
  simpa [img] using constructible_fibre_dimension (graph S v u) cx f fibres

variable {k : Type} [Field k]

private theorem nullary_regular (A : Phase k 0 n) (v : Vec (Alg k) 0 → Vec (Alg k) n → Alg k)
    (h : regOn (joint A.domain) (fun y ↦ v (front y) (back y))) : regOn (A.domain 0) (v 0) := by
  let pick : Fin (0+n) → Fin n := Fin.append Fin.elim0 id
  have back_eq (x : Vec (Alg k) n) : back (m := 0) (x ∘ pick) = x :=
    funext fun i ↦ congrArg x (Fin.append_right Fin.elim0 id i)
  have front_eq (x : Vec (Alg k) n) : front (n := n) (x ∘ pick) = 0 := Subsingleton.elim ..
  have mem (x : Vec (Alg k) n) (hx : x ∈ A.domain 0) : x ∘ pick ∈ joint A.domain := by
    change back (m := 0) (x ∘ pick) ∈ A.domain (front (n := n) (x ∘ pick))
    rwa [back_eq,front_eq]
  intro x hx
  obtain ⟨g,t,nz,eq⟩ := h _ (mem x hx)
  refine ⟨rename pick g,rename pick t,by simpa only [eval_rename] using nz,?_⟩
  intro y hy nonzero
  simpa only [front_eq,back_eq,eval_rename] using eq _ (mem y hy) (by simpa only [eval_rename] using nonzero)

/-- Boundedness supplies regularity of the inverse of projection on the
original coordinates of the geometric fibre. -/
theorem section_regular_of_bounded (A : Phase k 0 n) {b : ℕ} (size : A.bounded b) (i : Fin (n+2)) :
    regOn (A.domain 0) (fun x ↦ sectionPoint (A.value 0) (A.unit 0) x i) :=
  section_regular _ _ _ (nullary_regular A A.value size.2.2.2.1) (nullary_regular A A.unit size.2.2.2.2.1) i

/-- Pull the two graph masks back by coordinate projections, keeping the
original budget independent of coefficients. -/
theorem complexity_nullary (A : Phase k 0 n) {b : ℕ} (size : A.bounded b) :
    let c := n+2+b
    complexity (graph (A.domain 0) (A.value 0) (A.unit 0)) (c+c+c*c) := by
  let pick (j : Fin 2) : Fin ((0+n)+1) → Fin (n+2) :=
    Fin.append (Fin.append Fin.elim0 (fun i : Fin n ↦ i.castAdd 2)) (fun _ ↦ j.natAdd n)
  let read (v : Vec (Alg k) 0 → Vec (Alg k) n → Alg k) (y : Vec (Alg k) (0+n)) := v (front y) (back y)
  let mask (v) (j : Fin 2) := {y : Vec (Alg k) (n+2) | y ∘ pick j ∈ functionGraph (joint A.domain) (read v)}
  have test (v) (j : Fin 2) (y : Vec (Alg k) (n+2)) :
      y ∈ mask v j ↔ front y ∈ A.domain 0 ∧ back y j = v 0 (front y) := by
    let t := front (n := 1) (y ∘ pick j)
    have empty : front (n := n) t = 0 := Subsingleton.elim ..
    have source : back (m := 0) t = front y := by
      funext i
      apply congrArg y
      exact (Fin.append_left _ _ (i.natAdd 0)).trans (Fin.append_right Fin.elim0 _ i)
    have last : (y ∘ pick j) (Fin.last (0+n)) = back y j := by
      change y (pick j ((0 : Fin 1).natAdd (0+n))) = _
      simp [pick,back,Fin.append_right]
    change (back t ∈ A.domain (front t) ∧ _ = v (front t) (back t)) ↔ _
    rw [source,empty,last]
  have eq : mask A.value 0 ∩ mask A.unit 1 = graph (A.domain 0) (A.value 0) (A.unit 0) := by
    ext y
    rw [Set.mem_inter_iff,test,test]
    constructor
    · rintro ⟨⟨mem,val⟩,_,unit⟩
      exact ⟨mem,by funext j; fin_cases j <;> assumption⟩
    · rintro ⟨mem,coords⟩
      exact ⟨⟨mem,congrFun coords 0⟩,mem,congrFun coords 1⟩
  exact eq ▸ (size.2.1.pullCoordinates (pick 0)).inter (size.2.2.1.pullCoordinates (pick 1))

end BettiPhaseGraph
end DimensionGrowth
