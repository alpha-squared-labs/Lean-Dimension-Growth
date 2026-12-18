/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.PairFamilies
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest


end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.quarticHyperplaneTest : Prop :=
  ∀ {k : Type} [Field k] [Infinite k] {n : ℕ} {ι : Type} {U : Ultrafilter ι}
    {g : ι → Vec k (n+1)} {F : Poly k (n+1)},
    8 ≤ n+1 → F.IsHomogeneous 4 → Irreducible F → spread U g →
      ∀ᶠ i in U, integralAt F (g i)

theorem Result.quarticHyperplaneTest : Claim.quarticHyperplaneTest := by
  intro k _ _ n ι U g F size hom irr esc
  apply (U.em _).resolve_right
  intro bad
  have all : ∀ᶠ i in U, ∃ X Y, Presentation F (g i) X Y := by
    filter_upwards [bad,esc.nonzero (by omega),quarticLinearTest size hom irr esc] with i split ne out
    exact presentationOfSplit hom irr ne out split
  obtain ⟨X,Y,good,fst,snd⟩ := quarticPairFactors (by omega) esc all
  obtain ⟨P,dp,px⟩ := sharpPatchPlanes (by omega) esc 2 X
    (good.mono (fun _ h ↦ h.fst.totalDegree_le)) fst
  obtain ⟨Q,dq,qy⟩ := sharpPatchPlanes (by omega) esc 2 Y
    (good.mono (fun _ h ↦ h.snd.totalDegree_le)) snd
  have eq : F=P*Q := by
    apply sub_eq_zero.mp
    apply dense esc (by omega)
    filter_upwards [good,px,qy] with i pres pi qi
    intro x hx
    rw [map_sub,map_mul,pi x hx,qi x hx,pres.factor x hx,sub_self]
  have nonzero : P*Q ≠ 0 := eq ▸ irr.ne_zero
  have deg := hom.totalDegree irr.ne_zero
  rw [eq,totalDegree_mul_of_isDomain (left_ne_zero_of_mul nonzero) (right_ne_zero_of_mul nonzero)] at deg
  rcases irr.isUnit_or_isUnit eq with p|q
  · have := unitDegree p
    omega
  · have := unitDegree q
    omega

end DimensionGrowth
