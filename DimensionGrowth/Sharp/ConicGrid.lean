/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ConicFibres
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d r : ℕ}
variable {e : Fin (r+1) ≃ ConicTestGrid}

def signal (e : Fin (r+1) ≃ ConicTestGrid) (G : Poly k 6) : Vec k (r+1) :=
  fun i ↦ eval (chowGridPoint (e i)) G

theorem lineFunctional (e : Fin (r+1) ≃ ConicTestGrid) (v w : Vec k 4) :
    ∃ a : Vec k (r+1), ∀ G : Poly k 6, G.IsHomogeneous 2 →
      a ⬝ᵥ signal e G = eval (pluckerSix v w) G := by
  let S := homogeneousSubmodule (Fin 6) k 2
  let p (x : Vec k 6) : Dual k S := (aeval x : Poly k 6 →ₐ[k] k).toLinearMap.comp S.subtype
  let L (i) := p (chowGridPoint (e i))
  have sep : ⨅ i, (L i).ker ≤ (p (pluckerSix v w)).ker := by
    intro G h
    rw [Submodule.mem_iInf] at h
    change eval (pluckerSix v w) G.val = 0
    by_contra ne
    obtain ⟨j,nz⟩ := chowGrid_detects G.val G.property v w ne
    obtain ⟨i,rfl⟩ := e.surjective j
    exact nz (h i)
  obtain ⟨a,eq⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (mem_span_of_iInf_ker_le_ker sep)
  refine ⟨a,?_⟩
  intro G h
  have E := DFunLike.congr_fun eq (⟨G,h⟩ : S)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at E
  exact E

namespace PlaneCurve

variable (C D : PlaneCurve k)

def form := linearPullback (pluckerContraction C.y).mulVecLin C.Q

def grid (e : Fin (r+1) ≃ ConicTestGrid) := signal e C.form

theorem formHom : C.form.IsHomogeneous 2 := homogeneous_linearPullback _ C.hom

theorem value (v w : Vec k 4) :
    eval (pluckerSix v w) C.form = eval (dot C.y v • w - dot C.y w • v) C.Q := by
  rw [form,eval_linearPullback,Matrix.mulVecLin_apply,pluckerContraction_value]

theorem member (v : Vec k 4) : v ∈ C.pts ↔ ∀ w, eval (pluckerSix v w) C.form = 0 := by
  have zero : ∀ t : k, eval (t • v) C.Q = t^2 * eval v C.Q := fun t ↦ C.hom.eval_smul t v
  constructor
  · intro h w
    rw [C.value,h.1,zero_smul,zero_sub,←neg_smul,zero,h.2,mul_zero]
  intro vanish
  have on : dot C.y v = 0 := by
    by_contra ne
    obtain ⟨L,_,ran,irr⟩ := C.coord
    apply irr.ne_zero
    apply MvPolynomial.funext
    intro t
    have plane : dot C.y (L t) = 0 := ran.le (show L t ∈ L.range from ⟨t,rfl⟩)
    have z := vanish (L t)
    rw [C.value,plane,zero_smul,sub_zero,C.hom.eval_smul] at z
    rw [eval_linearPullback,map_zero]
    exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ ne)
  obtain ⟨u,_,nz⟩ := separate (S:=⊥) (a:=C.y) (by simpa using C.nz)
  have z := vanish u
  rw [C.value,on,zero_smul,zero_sub,←neg_smul,zero] at z
  exact ⟨on,(mul_eq_zero.mp z).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr nz))⟩

theorem gridNZ (e : Fin (r+1) ≃ ConicTestGrid) : C.grid e ≠ 0 := by
  obtain ⟨v,_,ne⟩ := separate (S:=⊥) (a:=C.y) (by simpa using C.nz)
  have bad : v ∉ C.pts := fun h ↦ ne h.1
  rw [C.member] at bad
  push Not at bad
  obtain ⟨w,nz⟩ := bad
  obtain ⟨i,val⟩ := chowGrid_detects _ C.formHom v w nz
  obtain ⟨j,rfl⟩ := e.surjective i
  exact fun h ↦ val (congrFun h j)

theorem gridRecover {c : k} (ne : c ≠ 0) (h : C.grid e = c • D.grid e) : C.pts = D.pts := by
  have eq := (chowGrid_proportional_iff _ _ C.formHom D.formHom c).mp (fun i ↦ by
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun h j)
  ext v
  simp only [C.member,D.member,eq,mul_eq_zero,ne,false_or]

end PlaneCurve

end DimensionGrowth.SharpTest

