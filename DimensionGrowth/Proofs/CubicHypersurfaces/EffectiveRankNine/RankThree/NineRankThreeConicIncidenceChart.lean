/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicTestDegree
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicIncidenceProjection

/-! The flat-phase incidence is a single chart in the scalar, displacement,
binary slope and frequency coordinates. -/
public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricConicFlatData
variable {k K : Type} [Field k] [Field K]

theorem incidence_complexity (D : QuadricConicFlatData k) (ι : k →+* K)
    (grad : ∀ i,(D.gradient i).totalDegree≤2) (outputs : ∀ i,(D.outputs i).totalDegree≤2) (linear : D.linear.totalDegree≤2) :
    complexity (D.incidence ι) 32 := by
  let vars : Vec (Poly K 21) 21 := X
  let s := front (m:=2) (n:=19) vars
  let b := back (m:=2) (n:=19) vars
  let h := front (m:=9) (n:=1) (front (m:=10) (n:=9) b)
  let a := back (m:=9) (n:=1) (front (m:=10) (n:=9) b) 0
  let w := back (m:=10) (n:=9) b
  let P := D.tests ((C : K →+* Poly K 21).comp ι) s h a w
  let eqs := List.ofFn (fun i : Fin 6 ↦ P (i.castAdd 4))
  let U : Chart K 21 := ⟨eqs++[P 6,P 7],[P 8,P 9]⟩
  have deg (i) : (P i).totalDegree≤10 := (D.tests_degree ι grad outputs linear s h a w
    (fun _ ↦ (totalDegree_X _).le) (fun _ ↦ (totalDegree_X _).le) (totalDegree_X _).le (fun _ ↦ (totalDegree_X _).le) i).trans (by decide)
  have bound : U.bounded 10 := by
    refine ⟨by simp [U,eqs],?_⟩
    intro p hp
    simp only [U,eqs,List.mem_append,List.mem_ofFn,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with ((⟨i,rfl⟩|rfl|rfl)|rfl|rfl) <;> exact deg _
  convert Chart.complexity_carrier bound using 1
  ext x
  have comp : (eval x).comp ((C : K →+* Poly K 21).comp ι)=ι := by ext r;simp
  have read := D.tests_map ((C : K →+* Poly K 21).comp ι) (eval x) s h a w
  rw [comp] at read
  have ev (i : Fin (6+4)) : eval x (P i)=D.tests ι (front (n:=19) x) (front (n:=1) (front (n:=9) (back (m:=2) x)))
      (back (m:=9) (n:=1) (front (n:=9) (back (m:=2) x)) 0) (back (m:=10) (back (m:=2) x)) i := by
    have es : (eval x) ∘ s=front (n:=19) x := funext fun _ ↦ eval_X ..
    have eh : (eval x) ∘ h=front (n:=1) (front (n:=9) (back (m:=2) x)) := funext fun _ ↦ eval_X ..
    have ea : eval x a=back (m:=9) (n:=1) (front (n:=9) (back (m:=2) x)) 0 := eval_X ..
    have ew : (eval x) ∘ w=back (m:=10) (back (m:=2) x) := funext fun _ ↦ eval_X ..
    rw [es,eh,ea,ew] at read
    exact congrFun read i
  simp [incidence,onTests,U,eqs,Chart.carrier,ev,and_assoc,Fin.forall_fin_succ]
end DimensionGrowth.QuadricConicFlatData
