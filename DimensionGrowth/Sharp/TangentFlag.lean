/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.TangentExclusion
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}
variable {w : Vec k (4*n)} {T : Submodule k (Vec k n)}

theorem planeInto (F : Poly k n) (z : Vec k n) (w : Vec k (4*n)) :
    (planeMap F z w).range ≤ spaceOf w := by
  rintro _ ⟨t,rfl⟩
  rw [planeMap,ternarySum]
  have mem (j : Fin 4) : rows w j ∈ spaceOf w := Submodule.subset_span ⟨j,rfl⟩
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.smul_mem _ _ (mem i.succ)) (Submodule.smul_mem _ _ (mem 0)))

def encode (M : Fin 4 → Vec k n) : Vec k (4*n) := fun j ↦
  M (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

@[simp] theorem rowsEncode (M : Fin 4 → Vec k n) : rows (encode M) = M := by
  funext i j
  simp [rows,encode]

theorem sumSingle (t : Vec k 3) : ∑ i, t i • Pi.single i (1:k) = t := by
  ext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem goodTangent.frame (h : goodTangent F y) (dir : J F y u ≠ 0) :
    ∃ w, y ∈ spaceOf w ∧ u ∈ spaceOf w ∧ ready F y w := by
  obtain ⟨_,_,L,_,inside,mem,irr⟩ := h
  let b (i : Fin 3) := (J F y u)⁻¹ • L (Pi.single i 1)
  let w := encode (Fin.cons u b)
  have r : rows w = Fin.cons u b := rowsEncode _
  have e (i : Fin 3) : projectRow F y (rows w 0) (rows w i.succ) = L (Pi.single i 1) := by
    have t : b i ∈ tangent F y :=
      (tangent F y).smul_mem _ (inside ⟨Pi.single i 1,rfl⟩)
    rw [r,Fin.cons_zero,Fin.cons_succ,projectRow,tangency.mp t,zero_smul,sub_zero]
    unfold b
    rw [
      smul_inv_smul₀ dir]
  have eq : planeMap F y w = L := by
    apply LinearMap.ext
    intro t
    rw [planeMap,ternarySum]
    simp only [e,←map_smul,←map_sum,sumSingle]
  have hu : rows w 0 ∈ spaceOf w := Submodule.subset_span ⟨0,rfl⟩
  rw [r,Fin.cons_zero] at hu
  exact ⟨w,planeInto F y w (by rwa [eq]),hu,by rwa [r,Fin.cons_zero],by rwa [eq]⟩

theorem visibleJ [Infinite k] (hx : x ∈ T) (hy : y ∈ T) (dir : J F x y ≠ 0) :
    visible T F := by
  by_contra miss
  apply dir
  exact Jvan (fun z hz ↦ Classical.byContradiction fun nz ↦ miss ⟨z,hz,nz⟩) hx hy

theorem goodTangent.scale (h : goodTangent F y) (hom : F.IsHomogeneous d)
    {c : k} (hc : c ≠ 0) : goodTangent F (c • y) := by
  obtain ⟨on,sm,L,inj,sub,mem,irr⟩ := h
  have nz := pow_ne_zero (d-1) hc
  have step (v) : J F (c • y) v = c^(d-1)*J F y v := (homPolar hom v).eval_smul _ _
  refine ⟨by rw [hom.eval_smul,on,mul_zero],?_,L,inj,?_,L.range.smul_mem _ mem,irr⟩
  · obtain ⟨u,hu⟩ := chooseDirection sm
    intro e
    exact mul_ne_zero nz hu ((step u).symm.trans (by rw [Jdot,e,zero_dotProduct]))
  intro v hv
  rw [tangency,step,tangency.mp (sub hv),mul_zero]

end DimensionGrowth.SharpTest

