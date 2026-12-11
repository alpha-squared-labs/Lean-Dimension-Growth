/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveHyperplaneBertini
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
import Mathlib.Algebra.MvPolynomial.Funext

/-! Grassmann coordinates for a plane inside a hyperplane. The first
nonpivot coordinate is eliminated. A test on the final plane can be
kept nonzero while the hyperplane is chosen in any nonempty open. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth
namespace PlaneGraphFlag

variable {p s m n : ℕ}

/-- Reorder the new hyperplane graph: the removed coordinate is first,
followed by the smaller chart in its given order. -/
def reorder (e : Fin p ⊕ Fin (s+1) ≃ Fin n) (a : Fin p ⊕ Fin s ≃ Fin m) : Fin (m+1) ≃ Fin n where
  toFun := Fin.cases (e (.inr 0)) (fun j ↦ e ((Sum.map id Fin.succ) (a.symm j)))
  invFun := Sum.elim (fun i ↦ (a (.inl i)).succ) (Fin.cases 0 (fun j ↦ (a (.inr j)).succ)) ∘ e.symm
  left_inv i := by
    cases i using Fin.cases with
    | zero => simp
    | succ i => obtain ⟨u,rfl⟩ := a.surjective i; cases u <;> simp
  right_inv i := by
    obtain ⟨u,rfl⟩ := e.surjective i
    cases u with
    | inl i => simp
    | inr j => cases j using Fin.cases <;> simp

/-- Matrix of the composed graph, without denominators. -/
def entries {R : Type} [CommRing R] (a : Fin p ⊕ Fin s ≃ Fin m) (w : Vec R m)
    (T : Vec R (p*s)) (l : Fin (p*(s+1))) : R :=
  let i := (finProdFinEquiv.symm l).1
  let j := (finProdFinEquiv.symm l).2
  Fin.cases (w (a (.inl i)) + ∑ j : Fin s, w (a (.inr j))*T (finProdFinEquiv (i,j)))
    (fun j ↦ T (finProdFinEquiv (i,j))) j

private theorem map_entries {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : Fin p ⊕ Fin s ≃ Fin m) (w : Vec R m) (T : Vec R (p*s)) :
    φ ∘ entries a w T = entries a (φ ∘ w) (φ ∘ T) := by
  funext l
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective l
  cases j using Fin.cases <;> simp [entries]

/-- The composition pulls back a final-plane open to a nonempty open
of smaller planes, for a hyperplane in any prescribed open. -/
theorem choose {k : Type} [Field k] [Infinite k] (a : Fin p ⊕ Fin s ≃ Fin m)
    (A : Poly k (p*(s+1))) (nz : A≠0) (P : Poly k m) (np : P≠0) :
    ∃ (w : Vec k m) (B : Poly k (p*s)), eval w P≠0 ∧ B≠0 ∧
      ∀ T, eval T B=eval (entries a w T) A := by
  have point {u : ℕ} (f : Poly k u) (nzero : f≠0) : ∃ x, eval x f≠0 := by
    by_contra! h
    exact nzero (MvPolynomial.funext fun x ↦ (h x).trans (map_zero _).symm)
  obtain ⟨W,hit⟩ := point A nz
  let T₀ (l : Fin (p*s)) := W (finProdFinEquiv ((finProdFinEquiv.symm l).1,(finProdFinEquiv.symm l).2.succ))
  let w₀ : Vec k m := Sum.elim (fun i ↦ W (finProdFinEquiv (i,(0 : Fin (s+1))))) (fun _ ↦ 0) ∘ a.symm
  have original : entries a w₀ T₀=W := by
    funext l
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective l
    cases j using Fin.cases with
    | zero => simp [entries,T₀,w₀]
    | succ j => simp only [entries,T₀,Equiv.symm_apply_apply,Fin.cases_succ]
  let D := aeval (entries a (X : Vec (Poly k m) m) (C ∘ T₀)) A
  have subst {u : ℕ} (v : Vec (Poly k u) m) (T : Vec (Poly k u) (p*s)) (x : Vec k u) :
      eval x (aeval (entries a v T) A)=eval (entries a (eval x ∘ v) (eval x ∘ T)) A := by
    change aeval x (aeval _ A)=_
    rw [comp_aeval_apply,aeval_eq_eval]
    exact congrArg (fun f ↦ eval f A) (map_entries (eval x) a v T)
  have eq (w : Vec k m) : eval w D = eval (entries a w T₀) A := by simpa [D,Function.comp_def] using subst X (C ∘ T₀) w
  have nd : D≠0 := fun z ↦ hit (by rw [←original,←eq,z,map_zero])
  obtain ⟨w,ow⟩ := point (P*D) (mul_ne_zero np nd)
  rw [map_mul,mul_ne_zero_iff,eq] at ow
  let B := aeval (entries a (C ∘ w) (X : Vec (Poly k (p*s)) (p*s))) A
  have result (T : Vec k (p*s)) : eval T B = eval (entries a w T) A := by simpa [B,Function.comp_def] using subst (C ∘ w) X T
  exact ⟨w,B,ow.1,fun h ↦ ow.2 (by rw [←result,h,map_zero]),result⟩

/-- The smaller graph and the eliminated linear coordinate give the
actual plane in the original homogeneous coordinates. -/
theorem composed {k : Type} [Field k] (e : Fin p ⊕ Fin (s+1) ≃ Fin n) (a : Fin p ⊕ Fin s ≃ Fin m)
    (w : Vec k m) (T : Vec k (p*s)) (y : Vec k p) :
    headGraphMap w (chartSectionMap a T y) ∘ (reorder e a).symm = chartSectionMap e (entries a w T) y := by
  funext j
  obtain ⟨j,rfl⟩ := e.surjective j
  cases j with
  | inl i => simp [headGraphMap_apply,chartSectionMap,chartVector,reorder]
  | inr j =>
    cases j using Fin.cases with
    | succ j => simp [headGraphMap_apply,chartSectionMap,chartVector,reorder,entries,vecMul,dotProduct,entryMatrix]
    | zero =>
      rw [Function.comp_apply,headGraphMap_apply]
      simp only [reorder,Equiv.coe_fn_symm_mk,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,Fin.cases_zero,Fin.cons_zero]
      rw [dot,←a.sum_comp (fun j ↦ w j * chartSectionMap a T y j),Fintype.sum_sum_type]
      simp only [chartSectionMap,chartVector,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,Equiv.symm_apply_apply,
        Sum.elim_inl,Sum.elim_inr,vecMul,dotProduct,entryMatrix,Matrix.of_apply,entries,Fin.cases_zero,
        mul_add,Finset.mul_sum,Finset.sum_add_distrib]
      rw [Finset.sum_comm (s:=Finset.univ (α:=Fin s))]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
      · ring
      · apply Finset.sum_congr rfl; intro j _; ring

end PlaneGraphFlag
end DimensionGrowth
