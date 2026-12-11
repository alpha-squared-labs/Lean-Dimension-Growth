/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection

/-! Count rational scales in a one-coordinate incidence, away from the
bounded locus of positive-dimensional fibres. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth

theorem ratioScaleFibreCover (m b t : ℕ) (cap : t≤m) :
    ∃ (c : ℕ) (A : ℝ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k]
      (W : Set (Vec (Alg k) (m+1))),complexity W b → dimAtMost W (t+1:ℕ) →
      ∃ U : Set (Vec (Alg k) m),complexity U c ∧ codimAtLeast U (m-t) ∧
        ∀ (z : Vec k m),¬geomGrid U z →
          CardBound {u : k | geomGrid W (Fin.append z (fun _ : Fin 1 ↦ u))} A := by
  obtain ⟨c,cover⟩ := largeFibreCover m 1 b t 0
  obtain ⟨A,count⟩ := finiteFieldConstructible_count b 1
  refine ⟨c,max A 0,le_max_right ..,?_⟩
  intro k _ _ W cx dim
  obtain ⟨U,cu,du,incl⟩ := cover (Alg k) W cx dim
  refine ⟨U,cu,Or.inr ⟨Nat.sub_le ..,?_⟩,?_⟩
  · rw [show m-(m-t)=t by omega]
    exact affineDim_le_of_dimAtMost du
  intro z away
  let ι := algebraMap k (Alg k)
  let V := {s : Vec (Alg k) 1 | Fin.append (extendVec ι z) s∈W}
  have small : dimAtMost V 0 := by
    by_contra big
    exact away (incl big)
  have cnt := count k V 0 (complexity.fibre cx (extendVec ι z)) small
  let S := {u : k | geomGrid W (Fin.append z (fun _ : Fin 1 ↦ u))}
  have maps : Set.MapsTo (fun u : k ↦ fun _ : Fin 1 ↦ u) S {s : Vec k 1 | geomGrid V s} := by
    intro u hu
    change Fin.append (extendVec ι z) (fun _ : Fin 1 ↦ ι u)∈W
    change extendVec ι (Fin.append z (fun _ : Fin 1 ↦ u))∈W at hu
    convert hu using 1
    funext i
    cases i using Fin.addCases <;> simp [extendVec]
  have card := Set.ncard_le_ncard_of_injOn _ maps (fun _ _ _ _ eq ↦ congrFun eq 0) cnt.1
  exact ⟨Set.toFinite _,((Nat.cast_le (α:=ℝ)).mpr card).trans ((by simpa using cnt.2 : _≤A).trans (le_max_left ..))⟩

end DimensionGrowth
