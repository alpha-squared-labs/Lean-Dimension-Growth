/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.MarkedFrame
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}
variable {w : Vec k (4*n)} {T : Submodule k (Vec k n)}

theorem noTernaryLine [Infinite k] (hom : F.IsHomogeneous d) (lo : 2 ≤ d)
    (L : Vec k 3 →ₗ[k] Vec k n) (irr : Irreducible (linearPullback L F))
    (rank : finrank k T = 2) (sub : T ≤ L.range) (van : ∀ y ∈ T, eval y F = 0) : False := by
  let S := T.comap L
  have all (v : Vec k 3) (h : v ∈ S) : eval v (linearPullback L F) = 0 := by
    rw [eval_linearPullback];exact van _ h
  obtain ⟨b,hb⟩ : ∃ b, b ∉ S := by
    by_contra! huge
    exact irr.ne_zero (MvPolynomial.funext fun v ↦ (all _ (huge v)).trans (map_zero _).symm)
  obtain ⟨a,kill,na⟩ := separate hb
  have ne : a ≠ 0 := by rintro rfl;exact na (dotProduct_zero _)
  have sub' : S ≤ flat a := fun v hv ↦ (dotProduct_comm ..).trans (kill v hv)
  have h := Submodule.finrank_map_le L S
  rw [show S.map L = T from Submodule.map_comap_eq_of_le sub,rank] at h
  have r : finrank k (flat a) ≤ 2 := Nat.le_of_succ_le_succ (flatRank ne).le
  have eq : S = flat a := Submodule.eq_of_le_of_finrank_le sub' (r.trans h)
  obtain ⟨u,hu,nz⟩ := noHyperplane irr
    (by rw [(homogeneous_linearPullback L hom).totalDegree irr.ne_zero];exact lo) ne
  exact nz (all _ (by rw [eq];exact hu))

theorem ternarySum (A : Fin 3 → Vec k n) (z : Vec k 3) :
    ternaryFrameMap A z = ∑ i, z i • A i := by
  funext j
  simp [ternaryFrameMap,mulVec,dotProduct,Finset.sum_apply,mul_comm]

def projectRow (F : Poly k n) (y u v : Vec k n) := J F y u • v - J F y v • u

def planeMap (F : Poly k n) (y : Vec k n) (w : Vec k (4*n)) :=
  ternaryFrameMap (fun i ↦ projectRow F y (rows w 0) (rows w i.succ))

theorem projectMem (F : Poly k n) (y : Vec k n) (hv : v ∈ spaceOf w) :
    projectRow F y (rows w 0) v ∈ (planeMap F y w).range := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    cases i using Fin.cases with
    | zero => simp [projectRow]
    | succ j =>
      refine ⟨Pi.single j 1,?_⟩
      simp [planeMap,ternarySum,Pi.single_apply,ite_smul]
  | zero => simp [projectRow,Jdot]
  | add x z _ _ hx hz =>
    have h := (planeMap F y w).range.add_mem hx hz
    simpa only [projectRow,Jdot,dotProduct_add,smul_add,add_smul,add_sub_add_comm] using h
  | smul c x _ hx =>
    have h := (planeMap F y w).range.smul_mem c hx
    simp only [projectRow,Jdot,dotProduct_smul,smul_sub,smul_eq_mul,mul_smul] at h ⊢
    rwa [smul_comm _ c x]

theorem noLineAt [Infinite k] (hom : F.IsHomogeneous d) (lo : 2 ≤ d)
    (dir : J F y (rows w 0) ≠ 0) (irr : Irreducible (linearPullback (planeMap F y w) F)) :
    ¬containedLine F (spaceOf w) y := by
  rintro ⟨S,dim,sub,hy,all⟩
  apply noTernaryLine hom lo _ irr dim _ all
  intro v hv
  have e := projectMem F y (sub hv)
  have zero := Jvan all hy hv
  rw [projectRow,zero,zero_smul,sub_zero] at e
  simpa only [inv_smul_smul₀ dir] using (planeMap F y w).range.smul_mem (J F y (rows w 0))⁻¹ e

end DimensionGrowth.SharpTest

