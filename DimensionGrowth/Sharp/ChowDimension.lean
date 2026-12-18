/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ChowSlices
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type} {n a r : ℕ}
variable {F P : Poly k 4} {e : Fin (r+1) ≃ ConicTestGrid}

def params (F P : Poly k 4) (e : Fin (r+1) ≃ ConicTestGrid) (j : Fin (r+1)) :=
  {u : Vec k (r+1) | u = 0 ∨ u j ≠ 0 ∧ ∃ x, Incident F P e u x}

theorem paramsScale (j : Fin (r+1)) (b : k) (u : Vec k (r+1))
    (h : u ∈ params F P e j) : b • u ∈ params F P e j := by
  by_cases nb : b = 0
  · exact Or.inl (by simp [nb])
  rcases h with rfl | ⟨piv,x,hx,C,on,sub,c,nc,rfl⟩
  · exact Or.inl (smul_zero _)
  exact Or.inr ⟨mul_ne_zero nb piv,x,hx,C,on,sub,b*c,mul_ne_zero nb nc,(smul_smul ..)⟩

theorem paramFormula {H G : ι → Poly k 4} {d b : ℕ}
    (dh : ∀ i, (H i).totalDegree ≤ d) (dg : ∀ i, (G i).totalDegree ≤ b)
    (e : Fin (r+1) ≃ ConicTestGrid) (h : ι → Fin (r+1)) :
    Uniform fun i z ↦ z ∈ params (H i) (G i) e (h i) := by
  unfold params
  exact (Uniform.vector Coords.self).either
    ((Uniform.zero (f:=fun i z ↦ z (h i)) (fun i ↦ Deg.coord (h i))).neg.both
      (Uniform.someVec (p:=fun i u x ↦ Incident (H i) (G i) e u x) (diagramFormula dh dg e)))

theorem paramDim (e : Fin (r+1) ≃ ConicTestGrid) (j : Fin (r+1))
    (hom : F.IsHomogeneous 4) (nz : F ≠ 0) (sp : Sparse F P) :
    dimAtMost (params F P e j) (2:ℕ) := by
  obtain ⟨b,h⟩ := Result.sharpChowIncidence (k:=k) e 4 pairCap
  have cb := h F P hom.totalDegree_le sp.cap
  obtain ⟨_,cover⟩ := largeFibreCover (r+1) 4 b 2 1
  obtain ⟨Y,_,dim,sub⟩ := cover k _ cb (diagramDim e nz sp ⟨b,cb⟩)
  have zero : dimAtMost ({0} : Set (Vec k (r+1))) (2:ℕ) := by
    rcases dimAtMost_zero_of_finite (Set.finite_singleton (0 : Vec k (r+1))) with z|⟨d,hz,le⟩
    · exact Or.inl z
    exact Or.inr ⟨d,hz,by omega⟩
  refine dimAtMost_subset ?_ (dimAtMost_union zero dim)
  rintro u (z | ⟨_,x,hx⟩)
  · exact Or.inl z
  exact Or.inr (sub (bigSlice hx))

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpChowDimension : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {r : ℕ}
    (e : Fin (r+1) ≃ ConicTestGrid), ∃ b : ℕ,
    ∀ {F P : Poly k 4}, F.IsHomogeneous 4 → F ≠ 0 → Sparse F P → ∀ j,
      complexity (params F P e j) b ∧ dimAtMost (params F P e j) (2:ℕ) ∧
        ∀ c : k, ∀ u ∈ params F P e j, c • u ∈ params F P e j

theorem Result.sharpChowDimension : Claim.sharpChowDimension := by
  intro k _ _ _ r e
  let I := {v : Poly k 4 × Poly k 4 × Fin (r+1) //
    v.1.totalDegree ≤ 4 ∧ v.2.1.totalDegree ≤ pairCap}
  obtain ⟨b,h⟩ := paramFormula (ι:=I) (H:=fun i ↦ i.val.1) (G:=fun i ↦ i.val.2.1)
    (d:=4) (b:=pairCap) (fun i ↦ i.property.1) (fun i ↦ i.property.2) e (fun i ↦ i.val.2.2)
  exact ⟨b,fun {F P} hom nz sp j ↦ ⟨h ⟨(F,P,j),hom.totalDegree_le,sp.cap⟩,
    paramDim e j hom nz sp,paramsScale j⟩⟩

end DimensionGrowth
