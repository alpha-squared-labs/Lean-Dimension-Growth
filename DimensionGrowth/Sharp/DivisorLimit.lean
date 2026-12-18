/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.HyperplaneTest
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m : ℕ} {ι : Type} {U : Ultrafilter ι}
  {A : ι → Submodule k (Vec k n)}
variable {g : ι → Vec k n}


theorem noLinearLimit [Infinite k] (move : Moving U A) (G : Poly k n)
    (deg : G.totalDegree=1) (nz : G ≠ 0) (many : ∀ᶠ i in U, contained G (A i)) : False := by
  obtain ⟨a,ha,eq⟩ := affine_linear_of_degree_one G deg
  obtain ⟨i,hit,out⟩ := (many.and (move.avoids a ha)).exists
  obtain ⟨x,hx,ne⟩ := separate out
  have origin := hit 0 (fun _ _ ↦ dotProduct_zero _)
  have value := hit x hx
  rw [eq,map_add,eval_C,evLin,dotProduct_zero,add_zero] at origin
  rw [eq,map_add,eval_C,evLin,origin,zero_add] at value
  exact ne value


end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpDivisorLimit : Prop :=
  ∀ {k : Type} [Field k] [Infinite k] (b n : ℕ), b+3 ≤ n →
    ∀ {ι : Type} (U : Ultrafilter ι) (A : ι → Submodule k (Vec k n)) (G : Poly k n),
      Moving U A → G.totalDegree ≤ b → G ≠ 0 → ¬ ∀ᶠ i in U, contained G (A i)

theorem Result.sharpDivisorLimit : Claim.sharpDivisorLimit := by
  intro k _ _ b
  induction b with
  | zero =>
    intro n _ ι U A G _ deg nz many
    obtain ⟨i,hit⟩ := many.exists
    have z := hit 0 (fun _ _ ↦ dotProduct_zero _)
    apply nz
    have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero deg)
    rw [eq,eval_C] at z
    exact eq.trans (by rw [z,map_zero])
  | succ b ih =>
    rintro (_|n) hn
    · omega
    intro ι U A G move deg nz many
    by_cases tiny : G.totalDegree ≤ b
    · exact sharpDivisorDescent b (n+1) (by omega) U A G move tiny nz many
    by_cases linear : G.totalDegree=1
    · exact noLinearLimit move G linear nz many
    obtain ⟨P,small,reg,after⟩ := sharpNormalQuotient move (by omega)
    obtain ⟨i,hit,dim,miss⟩ := (many.and (move.two.and (move.escapes P (properRank (by omega))))).exists
    obtain ⟨a,ha,h,hh,out,sep,eq,z,v,nz'⟩ := twoChoose dim miss G nz
    have ne : h ≠ 0 := by rintro e;exact out (e.symm ▸ P.zero_mem)
    obtain ⟨L,_,ran,sur,ker⟩ := restrictRows ne
    obtain ⟨Q,fac,nq,smallQ⟩ := cutDegree deg hit eq sep v nz' ran ker
    apply ih n (by omega) U _ Q (after h out _ sur ker) smallQ nq
    filter_upwards [many,reg _ dim miss] with j hj dis
    exact pushFactor ker dis hh ha sep fac hj

namespace SharpTest

theorem noDivisor {k : Type} [Field k] [Infinite k] {n : ℕ} {ι : Type} {U : Ultrafilter ι}
    {F : Poly k n} (irr : Irreducible F) (lo : 2 ≤ F.totalDegree) (size : F.totalDegree+3 ≤ n)
    {g : ι → Vec k n} (esc : spread U g) : ∀ᶠ i in U, ¬ hasLineFactor F (g i) := by
  apply (U.em _).resolve_left
  intro many
  let B (i) := if h : hasLineFactor F (g i) then h.choose else ⊥
  have good : ∀ᶠ i in U, finrank k (B i) = 2 ∧ g i ∈ B i ∧ contained F (B i) := by
    filter_upwards [many] with i hi
    rw [show B i = hi.choose from dite_eq_left hi]
    exact hi.choose_spec
  have rich : broad U B := by
    intro T ne
    filter_upwards [good,esc T ne] with i hi h
    exact fun sub ↦ h (sub hi.2.1)
  have van := good.mono (fun _ hi ↦ hi.2.2)
  apply Result.sharpDivisorLimit F.totalDegree n size U B F _ le_rfl irr.ne_zero van
  cases n with
  | zero => omega
  | succ n => exact noCommon irr lo (by omega) rich (good.mono fun _ hi ↦ hi.1) van

end SharpTest
end DimensionGrowth
