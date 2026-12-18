/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.CutComponents
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}
variable {w : Vec k (4*n)} {T : Submodule k (Vec k n)}

variable {L : Vec k m →ₗ[k] Vec k n}

theorem pullLine (inj : Function.Injective L) {V : Submodule k (Vec k m)}
    (rank : finrank k V = 2) (van : ∀ x ∈ V, eval x (linearPullback L F) = 0)
    {y : Vec k m} (hy : y ∈ V) : containedLine F L.range (L y) := by
  refine ⟨V.map L,(Submodule.equivMapOfInjective L inj V).finrank_eq.symm.trans rank,
    ?_,⟨y,hy,rfl⟩,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (eval_linearPullback ..).symm.trans (van x hx)

theorem lineWitness.pull (h : lineWitness F L.range) (inj : Function.Injective L) :
    lineWitness (linearPullback L F) ⊤ := by
  obtain ⟨P,cap,⟨_,⟨z,rfl⟩,on,nz⟩,test⟩ := h
  refine ⟨linearPullback L P,(linearPullback_totalDegree_le ..).trans cap,
    ⟨z,Submodule.mem_top,by rwa [eval_linearPullback],by rwa [eval_linearPullback]⟩,?_⟩
  rintro t ⟨S,dim,_,ht,all⟩
  rw [eval_linearPullback]
  exact test _ (pullLine inj dim all ht)

def doubleLift (L : Vec k m →ₗ[k] Vec k n) : Vec k (m+m) →ₗ[k] Vec k (n+n) where
  toFun z := Fin.append (L (firstPart z)) (L (lastPart z))
  map_add' x y := by
    have h : firstPart (m:=m) (n:=m) (x+y) = firstPart x + firstPart y := rfl
    have g : lastPart (m:=m) (n:=m) (x+y) = lastPart x + lastPart y := rfl
    rw [h,g,map_add,map_add]
    ext i
    cases i using Fin.addCases <;> simp only [Pi.add_apply,Pi.smul_apply,RingHom.id_apply,Fin.append_left,Fin.append_right]
  map_smul' a x := by
    have h : firstPart (m:=m) (n:=m) (a • x) = a • firstPart x := rfl
    have g : lastPart (m:=m) (n:=m) (a • x) = a • lastPart x := rfl
    rw [h,g,map_smul,map_smul]
    ext i
    cases i using Fin.addCases <;> simp only [Pi.add_apply,Pi.smul_apply,RingHom.id_apply,Fin.append_left,Fin.append_right]

theorem doubleLift_apply (x y : Vec k m) :
    doubleLift L (Fin.append x y) = Fin.append (L x) (L y) := by
  simp [doubleLift]

theorem pushConic [Infinite k] (inj : Function.Injective L) {x y : Vec k m}
    (h : commonConic (linearPullback L F) ⊤ x y) : commonConic F L.range (L x) (L y) := by
  obtain ⟨J,A,p,q,ij,_,ha,ia,hp,hq,dvd,rfl,rfl⟩ := h
  refine ⟨L.comp J,A,p,q,inj.comp ij,?_,ha,ia,hp,hq,?_,rfl,rfl⟩
  · rintro _ ⟨v,rfl⟩
    exact ⟨J v,rfl⟩
  have e : linearPullback (L.comp J) F = linearPullback J (linearPullback L F) := by
    apply MvPolynomial.funext
    intro t
    rw [eval_linearPullback,eval_linearPullback,eval_linearPullback];rfl
  rwa [e]

theorem conicWitness.pull [Infinite k] (h : conicWitness F L.range) (inj : Function.Injective L) :
    conicWitness (linearPullback L F) ⊤ := by
  obtain ⟨P,cap,⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,ox,oy,nz⟩,test⟩ := h
  refine ⟨linearPullback (doubleLift L) P,(linearPullback_totalDegree_le ..).trans cap,
    ⟨x,Submodule.mem_top,y,Submodule.mem_top,by rwa [eval_linearPullback],
      by rwa [eval_linearPullback],by rwa [eval_linearPullback,doubleLift_apply]⟩,?_⟩
  intro u v hu h
  rw [eval_linearPullback,doubleLift_apply]
  rw [eval_linearPullback] at hu
  exact test _ _ hu (pushConic inj h)

end DimensionGrowth.SharpTest

