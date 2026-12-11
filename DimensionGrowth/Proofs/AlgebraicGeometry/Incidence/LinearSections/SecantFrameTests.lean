/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SecantFrameDensity
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannChartHeights
import Mathlib.Algebra.MvPolynomial.Funext

/-! Polynomial tests in the maximal minors of a frame can be met
with every row on a spanning irreducible set of codimension one less
than the number of rows. The other rows are kept fixed at each step. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n c d : ℕ}

/-- The entries of an ordered tuple in the coordinates of its matrix. -/
@[expose] def secantFrameEntries {k : Type} {r n : ℕ} (y : Fin r → Vec k n) (t : Fin r × Fin n) := y t.1 t.2

/-- Any nonempty open test on frames that is invariant under adding
other rows can be met by a frame of points of the set. -/
theorem primeSet_secantFrameTest {S : Set (Vec k n)} (prime : (vanishingIdeal k S).IsPrime)
    (spans : Submodule.span k S=⊤) (dim : affineDim S=d) (size : d+c=n)
    (A : MvPolynomial (Fin (c+1) × Fin n) k) (initial : ∃ y, eval (secantFrameEntries y) A≠0)
    (invariant : ∀ (y : Fin (c+1) → Vec k n) (i : Fin (c+1)) (z : Vec k n)
      (v : Vec k n), v∈Submodule.span k (Set.range (y ∘ i.succAbove)) →
      eval (secantFrameEntries (Function.update y i (z+v))) A=eval (secantFrameEntries (Function.update y i z)) A) :
    ∃ y : Fin (c+1) → Vec k n, (∀ i, y i∈S) ∧ eval (secantFrameEntries y) A≠0 := by
  classical
  obtain ⟨p,hp,_,smooth⟩ := primeSet_regularTangentPoint prime dim (A:=1) prime.one_notMem
  obtain ⟨f,w,eqs,members,det⟩ := spanningSet_conormalFrame spans p (smooth ▸ size)
  let H := jacobian f p
  let allowed (T : Finset (Fin (c+1))) (i : Fin (c+1)) : Set (Vec k n) := if i∈T then S else Set.univ
  have anyPrime : (vanishingIdeal k (Set.univ : Set (Vec k n))).IsPrime := by
    have eq : vanishingIdeal k (Set.univ : Set (Vec k n))=⊥ := bot_unique fun a ha ↦
      MvPolynomial.funext fun x ↦ (ha x (Set.mem_univ _)).trans (map_zero _).symm
    rw [eq]; infer_instance
  have go (T : Finset (Fin (c+1))) : ∃ y : Fin (c+1) → Vec k n,
      (∀ a,y a∈allowed T a) ∧ eval (secantFrameEntries y) A≠0 := by
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨y,hy⟩ := initial
      exact ⟨y,by simp [allowed],hy⟩
    | @insert i T fresh ih =>
      let M : Matrix (Fin c) (Fin c) (MvPolynomial (Fin (c+1) × Fin n) k) :=
        Matrix.of fun a b ↦ ∑ j, C (H a j)*X (i.succAbove b,j)
      have normal (y : Fin (c+1) → Vec k n) :
          eval (secantFrameEntries y) M.det=(Matrix.of fun a b ↦ H.mulVec (y (i.succAbove b)) a).det := by
        rw [RingHom.map_det]
        congr 1
        ext a b
        simp [M,secantFrameEntries,mulVec,dotProduct]
      let F (b : Bool) := if b then M.det else A
      obtain ⟨y,ok,good⟩ := primeSets_simultaneousTupleNonvanishing (allowed T)
        (fun a ↦ by by_cases ha : a∈T <;> simp [allowed,ha,prime,anyPrime]) F (fun b ↦ by
          cases b with
          | false =>
            obtain ⟨a,ha,test⟩ := ih
            exact ⟨a,ha,test⟩
          | true =>
            let z := i.insertNth (α:=fun _ ↦ Vec k n) p w
            refine ⟨z,fun a ↦ ?_,?_⟩
            · have h : z a∈S := by
                by_cases same : a=i
                · simpa [z,same] using hp
                · obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq same
                  simpa [z] using members b
              by_cases ha : a∈T <;> simp [allowed,ha,h]
            · change eval (secantFrameEntries z) M.det≠0
              simpa only [normal,z,Fin.insertNth_apply_succAbove] using det)
      have hit : eval (secantFrameEntries y) A≠0 := good false
      have transverse := normal y ▸ (show eval (secantFrameEntries y) M.det≠0 from good true)
      let vars (t : Fin (c+1) × Fin n) : Poly k n := if t.1=i then X t.2 else C (y t.1 t.2)
      let G := aeval vars A
      have evaluate (z : Vec k n) : eval z G=eval (secantFrameEntries (Function.update y i z)) A := by
        change aeval (R:=k) z (aeval vars A)=_
        rw [comp_aeval_apply,aeval_eq_eval]
        apply congrArg (fun l ↦ eval l A)
        funext t
        by_cases h : t.1=i <;> simp [vars,secantFrameEntries,h]
      have nz : G≠0 := by
        intro h
        have eq := evaluate (y i)
        rw [h,map_zero,Function.update_eq_self] at eq
        exact hit eq.symm
      obtain ⟨z,hz,v,hv,value⟩ := primeSet_transverseDirections_dense prime dim size f eqs p hp
        (y ∘ i.succAbove) transverse G nz
      refine ⟨Function.update y i z,fun a ↦ ?_,?_⟩
      · by_cases same : a=i
        · simpa [same,allowed] using hz
        · simpa [allowed,same] using ok a
      · rwa [evaluate,invariant y i z v hv] at value
  obtain ⟨y,on,good⟩ := go Finset.univ
  exact ⟨y,fun i ↦ by simpa [allowed] using on i,good⟩

end DimensionGrowth
