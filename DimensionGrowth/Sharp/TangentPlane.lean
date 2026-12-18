/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.MarkedPlane
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}

def goodTangent (F : Poly k n) (y : Vec k n) :=
  eval y F = 0 ∧ gradientAt F y ≠ 0 ∧
  ∃ L : Vec k 3 →ₗ[k] Vec k n, Function.Injective L ∧ L.range ≤ tangent F y ∧
    y ∈ L.range ∧ Irreducible (linearPullback L F)

theorem sliceTangent [CharZero k] [IsAlgClosed k] {F : Poly k (n+1)} {y : Vec k (n+1)}
    (hom : F.IsHomogeneous d) (hd : 2 ≤ d) (on : eval y F = 0)
    (ne : gradientAt F y ≠ 0) (tip : ¬central F y)
    (ok : integralAt F (gradientAt F y)) : goodTangent F y := by
  obtain ⟨T,inj,ran,_,_⟩ := restrictRows ne
  change T.range = tangent F y at ran
  have mem : y ∈ T.range := by rw [ran,tangency,eulerJ hom,on,mul_zero]
  obtain ⟨v,hv⟩ := mem
  have nt : polar (linearPullback T F) v ≠ 0 := by
    rw [polar_linearPullback,hv]
    intro zero
    apply tip
    intro z hz
    obtain ⟨w,rfl⟩ : z ∈ T.range := by rwa [ran]
    rw [←eval_linearPullback,zero,map_zero]
  obtain ⟨L,il,hl,ir⟩ := markedPlane (homogeneous_linearPullback T hom) (ok T inj ran) hd nt
  refine ⟨on,ne,T.comp L,inj.comp il,?_,?_,?_⟩
  · rw [←ran];rintro _ ⟨w,rfl⟩;exact ⟨L w,rfl⟩
  · obtain ⟨w,hw⟩ := hl
    exact ⟨w,by rw [LinearMap.comp_apply,hw,hv]⟩
  · have eq : linearPullback (T.comp L) F = linearPullback L (linearPullback T F) := by
      apply MvPolynomial.funext
      intro a
      rw [eval_linearPullback,eval_linearPullback,eval_linearPullback]
      rfl
    exact eq ▸ ir

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpTangentPlane : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n d : ℕ} {F : Poly k n}
    {U : Ultrafilter (Vec k n)}, 8 ≤ n → (d = 4 ∨ d = 5) → F.IsHomogeneous d → Irreducible F →
    (∀ v, polar F v = 0 → v = 0) → General F U → ∀ᶠ y in U, goodTangent F y

theorem Result.sharpTangentPlane : Claim.sharpTangentPlane := by
  intro k _ _ _ n d F U size deg hom irr full s
  cases n with
  | zero => omega
  | succ n =>
    have esc := s.normals hom (by omega) irr full
    have ints : ∀ᶠ y in U, integralAt F (gradientAt F y) := by
      rcases deg with rfl | rfl
      · exact quarticHyperplaneTest size hom irr esc
      · exact quinticHyperplaneTest size hom irr esc
    filter_upwards [s.on,esc.nonzero (by omega),sharpTangentPoint (by omega) hom irr s,
      ints] with y on ne out hit
    exact sliceTangent hom (by omega) on ne (out ne) hit

end DimensionGrowth
