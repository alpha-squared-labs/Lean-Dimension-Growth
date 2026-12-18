/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.MoveTangent
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}

theorem followNonzero [CharZero k] (hom : F.IsHomogeneous d) (lo : 3 ≤ d)
    (on : eval y F = 0) (tip : central F y)
    (hv : J F y v = 0) (e : eval v F ≠ 0) (hu : J F y u ≠ 0) :
    J (follow F (sliding F v u)) y v ≠ 0 := by
  have dL : (fun i ↦ J (sliding F v u i) y v) = J (polar F u) y v • v := by
    ext i
    rw [sliding,Jsub,Jmul,Jmul,JC,JC,eval_C,eval_C,hessianZero hom lo on tip hv]
    simp [mul_comm]
  have hv' := tangency.mpr hv
  rw [Jfollow,dL,slideEv,hv,zero_smul,sub_zero,
    Jvan tip ((tangent F y).smul_mem _ hv') ((tangent F y).smul_mem _ hv'),add_zero]
  change eval _ (polar F v) ≠ 0
  rw [(homPolar hom v).eval_smul]
  exact mul_ne_zero (pow_ne_zero _ hu) (show J F v v ≠ 0 by
    rw [eulerJ hom]; exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) e)

theorem chooseDirection (ne : gradientAt F y ≠ 0) : ∃ u, J F y u ≠ 0 := by
  obtain ⟨u,_,nz⟩ := separate (S:=⊥) (a:=gradientAt F y) (by simpa)
  exact ⟨u,by rwa [Jdot]⟩

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpTangentPoint : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {n d : ℕ} {F : Poly k n}
    {U : Ultrafilter (Vec k n)}, 3 ≤ d → F.IsHomogeneous d → Irreducible F →
    General F U → ∀ᶠ y in U, gradientAt F y ≠ 0 → ¬central F y

theorem Result.sharpTangentPoint : Claim.sharpTangentPoint := by
  intro k _ _ n d F U lo hom irr s
  apply (U.em _).resolve_right
  intro bad
  have many : ∀ᶠ y in U, gradientAt F y ≠ 0 ∧ central F y := by
    filter_upwards [bad] with y b
    simpa using b
  obtain ⟨y,on,ne,tip⟩ := (s.on.and many).exists
  obtain ⟨u,hu⟩ := chooseDirection ne
  obtain ⟨v,hv,e⟩ := noHyperplane irr (by rw [hom.totalDegree irr.ne_zero];omega) ne
  have hv' : J F y v = 0 := (Jdot ..).trans hv
  obtain ⟨R,eq⟩ := s.divides (many.mono fun _ h ↦ followVanish h.2 v u)
  apply followNonzero hom lo on tip hv' e hu
  rw [eq,Jmul,hv',on,zero_mul,zero_mul,add_zero]

end DimensionGrowth
