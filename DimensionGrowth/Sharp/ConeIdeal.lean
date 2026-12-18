/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.PlaneCone
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d r : ℕ}

theorem dimDrop {S T : Set (Vec k n)} (pr : (vanishingIdeal k S).IsPrime)
    (le : T ⊆ S) {P : Poly k n} (bad : P ∉ vanishingIdeal k S)
    (van : P ∈ vanishingIdeal k T) : affineDim T + 1 ≤ affineDim S := by
  let I := vanishingIdeal k S
  let J := vanishingIdeal k T
  have incl : I ≤ J := fun _ h z hz ↦ h z (le hz)
  have nz : Ideal.Quotient.mk I P ≠ 0 := fun e ↦ bad (Ideal.Quotient.eq_zero_iff_mem.mp e)
  exact ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor incl)
    (Ideal.Quotient.factor_surjective incl) (mem_nonZeroDivisors_of_ne_zero nz)
    (show Ideal.Quotient.factor incl (Ideal.Quotient.mk I P) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr van)

theorem sameClosed {S T : Set (Vec k n)} (pr : (vanishingIdeal k S).IsPrime)
    (closed : zeroLocus k (vanishingIdeal k T) = T) (le : T ⊆ S)
    (dt : affineDim T = (d:ℕ)) (ds : affineDim S = (d:ℕ)) : S = T := by
  refine Set.Subset.antisymm ?_ le
  intro x hx
  rw [←closed]
  intro P hp
  by_contra ne
  have e := dimDrop pr le (P:=P) (fun h ↦ ne (h x hx)) hp
  rw [ds,dt] at e
  exact Nat.not_succ_le_self d (by exact_mod_cast e)

namespace PlaneCurve

variable (C : PlaneCurve k)

theorem somePoint : ∃ x ∈ C.pts, x ≠ 0 := by
  by_contra! zero
  have fin : C.pts.Finite := (Set.finite_singleton 0).subset (fun z h ↦ zero z h)
  have le := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite fin)
  rw [C.dim] at le
  norm_num at le

theorem projective : IsProjectiveIdeal (vanishingIdeal k C.pts) := by
  obtain ⟨x,hx,nz⟩ := C.somePoint
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  exact ⟨fun f hf j z hz ↦ pieceVanish (fun t ↦ hf _ (C.smul t hz)) j,
    C.prime,i,fun h ↦ hi (by simpa using h x hx)⟩

theorem degree : ∃ e > 0, DimDegree (vanishingIdeal k C.pts) 1 e := by
  obtain ⟨a,b,pos,deg⟩ := projectiveIdeal_has_dimDegree _ C.projective
  have e := coneDimension_of_dimDegree _ C.projective deg
  change affineDim C.pts = _ at e
  rw [C.dim] at e
  have eq : a+1 = 2 := by exact_mod_cast e.symm
  obtain rfl : a = 1 := by omega
  exact ⟨b,pos,deg⟩

theorem openDim {P : Poly k 4} {x : Vec k 4} (hx : x ∈ C.pts) (nz : eval x P ≠ 0) :
    affineDim {z | z ∈ C.pts ∧ eval z P ≠ 0} = 2 := by
  have e : vanishingIdeal k {z | z ∈ C.pts ∧ eval z P ≠ 0} = vanishingIdeal k C.pts := by
    apply le_antisymm
    · apply vanishingIdeal_le_prime_of_open _ C.prime P (fun h ↦ nz (h x hx))
      intro z hz ne
      exact ⟨C.closed ▸ hz,ne⟩
    exact fun _ h _ hz ↦ h _ hz.1
  rw [affineDim,e];exact C.dim

theorem common {F : Poly k 4} (inside : ∀ z ∈ C.pts, eval z F = 0)
    {x y : Vec k 4} (hx : x ∈ C.pts) (hy : y ∈ C.pts) : commonConic F ⊤ x y := by
  obtain ⟨L,inj,ran,irr⟩ := C.coord
  obtain ⟨p,rfl⟩ : x ∈ L.range := by rw [ran];exact hx.1
  obtain ⟨q,rfl⟩ : y ∈ L.range := by rw [ran];exact hy.1
  exact ⟨L,_,p,q,inj,le_top,homogeneous_linearPullback _ C.hom,irr,
    (eval_linearPullback ..).trans hx.2,(eval_linearPullback ..).trans hy.2,
    (C.idealTest ran irr F).mp inside,rfl,rfl⟩

end PlaneCurve

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpConicCone : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (C : PlaneCurve k),
    affineDim C.pts = 2 ∧ IsProjectiveIdeal (vanishingIdeal k C.pts) ∧
    (∃ e > 0, DimDegree (vanishingIdeal k C.pts) 1 e) ∧
    ∀ F : Poly k 4, (∀ z ∈ C.pts, eval z F = 0) →
      ∀ x ∈ C.pts, ∀ y ∈ C.pts, commonConic F ⊤ x y

theorem Result.sharpConicCone : Claim.sharpConicCone := by
  intro k _ _ _ C
  exact ⟨C.dim,C.projective,C.degree,fun _ h _ hx _ hy ↦ C.common h hx hy⟩

end DimensionGrowth
