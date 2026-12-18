/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.AvoidLines
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type} {n a r : ℕ}
variable {F P : Poly k 4} {e : Fin (r+1) ≃ ConicTestGrid}
variable {A : Poly k (4+4)} {G H : Poly k 4} {x y : Vec k 4}
variable {u v : Vec k 4}

theorem simpleLine (h : Fin.append u v ∉ parametrized (badTangent F G) markedLine) (s : k)
    (on : eval (u+s • v) F = 0) : eval (u+s • v) G ≠ 0 ∧ J F (u+s • v) v ≠ 0 := by
  suffices ne : eval (u+s • v) G * J F (u+s • v) v ≠ 0 from
    ⟨left_ne_zero_of_mul ne,right_ne_zero_of_mul ne⟩
  exact fun z ↦ h ⟨Fin.append v (u+s • v),by simp only [badTangent,Set.mem_ofPred_eq,fstBlock,sndBlock]; exact ⟨on,z⟩,fun _ ↦ s,
    by simp [markedLine]⟩

theorem separatedLine (h : Fin.append u v ∉ parametrized (forbidden F F A) joiningLine)
    {s t : k} (ne : s ≠ t) (hs : eval (u+s • v) F = 0) (ht : eval (u+t • v) F = 0) :
    eval (Fin.append (u+s • v) (u+t • v)) A ≠ 0 := by
  intro z
  have diff : (u+t • v) - (u+s • v) = (t-s) • v := by rw [sub_smul]; abel
  have dt : t-s ≠ 0 := sub_ne_zero.mpr ne.symm
  apply h
  refine ⟨Fin.append (u+t • v) (u+s • v),by simp [forbidden,hs,ht,z],
    ![-s/(t-s),(t-s)⁻¹],?_⟩
  simp [joiningLine,diff,smul_smul,dt,neg_smul]

theorem rootsOfLine (hom : F.IsHomogeneous 4) (nv : eval v F ≠ 0)
    (der : ∀ t : k, eval (u+t • v) F = 0 → J F (u+t • v) v ≠ 0) :
    ∃ T : Finset k, T.card = 4 ∧ ∀ t ∈ T, eval (u+t • v) F = 0 := by
  let p := linePoly F u v
  have lead : p.coeff 4 ≠ 0 := by
    unfold p linePoly
    rwa [coeff_aeval_C_add_C_mul_X_of_isHomogeneous hom]
  have nz : p ≠ 0 := fun h ↦ lead (by simp [h])
  have deg : p.natDegree = 4 := le_antisymm ((boundLine ..).trans hom.totalDegree_le)
    (Polynomial.le_natDegree_of_ne_zero lead)
  obtain ⟨q,ev,d⟩ := affineLine_polar_evaluation F u v
  have eq : p = q := Polynomial.funext fun t ↦ by rw [ev,show p = linePoly F u v from rfl,atLine]
  have sep : p.Separable := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k p p.derivative).mpr
    intro t
    simp only [Polynomial.coe_aeval_eq_eval,eq,ev,d]
    exact or_iff_not_imp_left.mpr fun h ↦ der t (not_not.mp h)
  refine ⟨p.roots.toFinset,?_,fun t ht ↦ ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots sep),
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots,deg]
  exact (atLine F u v t).symm.trans ((Polynomial.mem_roots nz).mp (Multiset.mem_toFinset.mp ht))

end DimensionGrowth.SharpTest

